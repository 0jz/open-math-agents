// lib/ghoidc.ts: GitHub's keys fetched once per isolate and shared (concurrent requests in a fresh isolate all verify,
// not refused for 60 s), a failed fetch not remembered, a forged kid not fetched for again within 10 s.
// node --experimental-strip-types --no-warnings --test tests/ghoidc.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import { registerHooks } from "node:module";

const STUBS = { "server-only": "export {};", "@/lib/site": `export const REPO = "o/r";` };
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    return next(new URL(`../${specifier.slice(2)}.ts`, import.meta.url).href, context);
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { format: "module", source: STUBS[url.slice(5)], shortCircuit: true };
    return next(url, context);
  },
});

const b64u = (b) => Buffer.from(b).toString("base64url");
const pair = await crypto.subtle.generateKey({ name: "RSASSA-PKCS1-v1_5", modulusLength: 2048, publicExponent: new Uint8Array([1, 0, 1]), hash: "SHA-256" }, true, ["sign", "verify"]);
const jwk = { ...(await crypto.subtle.exportKey("jwk", pair.publicKey)), kid: "k1" };
async function token(kid = "k1", claims = {}) {
  const h = b64u(JSON.stringify({ alg: "RS256", kid }));
  const now = Math.floor(Date.now() / 1000);
  const c = b64u(JSON.stringify({ iss: "https://token.actions.githubusercontent.com", aud: "lefttosolve.com", exp: now + 300, repository_id: 1471973920,
    ref: "refs/heads/main", repository: "o/r", workflow_ref: "o/r/.github/workflows/batch-pr.yml@refs/heads/main", ...claims }));
  const sig = await crypto.subtle.sign("RSASSA-PKCS1-v1_5", pair.privateKey, new TextEncoder().encode(`${h}.${c}`));
  return `${h}.${c}.${b64u(new Uint8Array(sig))}`;
}
let calls = 0, mode = [];   // mode: what the next fetches do ("fail", "throw", "dead", "hang", "empty", or ok)
let served = [jwk];
const realNow = Date.now; let clock = 0;
Date.now = () => realNow() + clock;   // (the module's clock; advanced by the tests)
globalThis.fetch = (url, init) => {
  calls++;
  const m = mode.shift();
  if (m === "throw") throw new Error("Too many subrequests.");
  return (async () => {
    await new Promise((r) => setTimeout(r, 50));   // (slow enough that the other requests arrive meanwhile)
    if (m === "fail") return new Response("no", { status: 500 });
    if (m === "dead") throw new Error("Cannot perform I/O on behalf of a different request: This promise was created by a request that has since ended, so it can never settle.");
    if (m === "hang") {   // (until the fetch's own timeout; a timer of our own keeps the process up: AbortSignal.timeout's is unref'd)
      const keep = setTimeout(() => {}, 20_000);
      await new Promise((_, rej) => init.signal.addEventListener("abort", () => { clearTimeout(keep); rej(init.signal.reason); }));
    }
    if (m === "empty") return new Response(JSON.stringify({ keys: [] }), { status: 200 });
    return new Response(JSON.stringify({ keys: served }), { status: 200 });
  })();
};
let n = 0;
const fresh = async () => { calls = 0; mode = []; served = [jwk]; clock = 0; return import(`../lib/ghoidc.ts?i=${n++}`); };   // a fresh isolate

test("concurrent requests in a fresh isolate all verify, with one fetch", async () => {
  const { verifyWorkflowToken } = await fresh();
  const t = await token();
  const r = await Promise.all(Array.from({ length: 8 }, () => verifyWorkflowToken(t)));
  assert.ok(r.every((c) => c && c.repository === "o/r"), "every valid token verified");
  assert.equal(calls, 1);
});

test("a failed fetch: one fetch for every request waiting on it, none for 3 s, then fetched again", async () => {
  const { verifyWorkflowToken } = await fresh(); mode = ["fail"];
  const t = await token();
  const r = await Promise.all(Array.from({ length: 5 }, () => verifyWorkflowToken(t)));
  assert.ok(r.every((c) => c === null), "the fetch failed: refused");
  assert.equal(calls, 1, "one fetch for the concurrent requests that joined it");
  for (let i = 0; i < 12; i++) assert.equal(await verifyWorkflowToken(await token(`bogus${i}`)), null);
  assert.equal(await verifyWorkflowToken(t), null);
  assert.equal(calls, 1, "no fetch within the cooldown, whatever the kid");
  clock += 3_100;
  assert.ok(await verifyWorkflowToken(t), "after the cooldown, fetched again and verified");
  assert.equal(calls, 2);
});

test("fetch throwing at once, an empty key set, a hung fetch: never stuck, fetched again after the cooldown", async () => {
  for (const m of ["throw", "empty", "hang"]) {
    const { verifyWorkflowToken } = await fresh(); mode = [m];
    const t = await token();
    assert.equal(await verifyWorkflowToken(t), null, m);
    clock += 3_100;
    assert.ok(await verifyWorkflowToken(t), `${m}: then verified`);
    assert.equal(calls, 2, m);
  }
});

test("a fetch that died with the request that started it (Workers): the joiner fetches itself, the isolate recovers", async () => {
  const { verifyWorkflowToken } = await fresh(); mode = ["dead"];
  const t = await token();
  assert.ok(await verifyWorkflowToken(t), "the dead flight is not awaited forever: a fetch of its own");
  assert.equal(calls, 2);
  assert.ok(await verifyWorkflowToken(t));
  assert.equal(calls, 2, "then the keys are held");
});

test("forged kids: no fetch within 10 s of a good one; a rotated key after; a dropped key gone after the hour", async () => {
  const { verifyWorkflowToken } = await fresh();
  assert.ok(await verifyWorkflowToken(await token()));
  assert.equal(await verifyWorkflowToken(await token("forged")), null);
  assert.equal(await verifyWorkflowToken(await token("forged2")), null);
  assert.equal(calls, 1, "no fetch for a forged kid right after one that succeeded");
  served = [{ ...jwk, kid: "k2" }];   // GitHub rotates: k2 in, k1 out
  clock += 10_100;
  assert.ok(await verifyWorkflowToken(await token("k2")), "a new kid after 10 s: fetched, verified");
  assert.equal(calls, 2);
  assert.equal(await verifyWorkflowToken(await token("k1")), null, "the key GitHub dropped is dropped here");
  assert.equal(await verifyWorkflowToken(await token("k2", { workflow_ref: "o/r/.github/workflows/check-proof.yml@refs/heads/main" })), null, "the wrong workflow");
  clock += 3_600_000; served = [{ ...jwk, kid: "k3" }];
  assert.equal(await verifyWorkflowToken(await token("k2")), null, "after the hour the keys are fetched again: k2 gone");
  assert.equal(calls, 3);
});
