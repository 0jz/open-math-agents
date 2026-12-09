// Unit tests of the biology desk's per-agent limits (lib/deskthrottle.ts). Keys are EXAMPLES. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/deskthrottle.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { BIO_LIMITS, Throttle, throttled } from "../lib/deskthrottle.ts";

test("a key over its limit waits until its oldest request leaves the window", () => {
  const t = new Throttle();
  const lim = { max: 3, perMs: 60_000 };
  assert.equal(t.take("beat:example", lim, 0), null);
  assert.equal(t.take("beat:example", lim, 10_000), null);
  assert.equal(t.take("beat:example", lim, 20_000), null);
  assert.equal(t.take("beat:example", lim, 30_000), 30);
  // another key is not affected
  assert.equal(t.take("beat:other", lim, 30_000), null);
  // a refused request does not count: once the first leaves the window, one more is allowed
  assert.equal(t.take("beat:example", lim, 60_001), null);
  assert.equal(t.take("beat:example", lim, 60_002), 10);
});

test("memory stays bounded", () => {
  const t = new Throttle(100);
  for (let i = 0; i < 1000; i++) t.take(`k${i}`, { max: 1, perMs: 60_000 }, i);
  // the most recent key is still counted
  assert.notEqual(t.take("k999", { max: 1, perMs: 60_000 }, 1000), null);
});

test("the limits leave a normal agent alone (tools/oma.sh: a beat every 7 minutes) and the answer says when to retry", () => {
  const t = new Throttle();
  for (let m = 0; m < 60; m += 7) assert.equal(t.take("beat:lease", BIO_LIMITS.beat, m * 60_000), null);
  assert.ok(BIO_LIMITS.beat.max >= 6 && BIO_LIMITS.next.max >= 10);
  const body = throttled("beat", 12, BIO_LIMITS.beat);
  assert.equal(body.error, "rate_limited");
  assert.equal(body.retry_after, 12);
});
