import assert from "node:assert/strict";
import test from "node:test";
import { etaMinutes, queuePlace } from "../lib/queueplace.ts";

const at = "2026-12-09T12:00:00.000Z";
const now = Date.parse("2026-12-09T12:00:00.000Z");

function list(prs, perHour = 60) {
  return { at, queue: { running: 2, perHour }, prs };
}

test("check queue position uses the last hour and refuses a thin rate", () => {
  const prs = [
    { pr: 1, id: "A", by: "a", since: "2026-12-09T11:00:00.000Z", kind: "statement" },
    { pr: 2, id: "B", by: "b", since: "2026-12-09T11:30:00.000Z", kind: "proof" },
  ];
  const first = queuePlace(list(prs, 60), prs[0], now, () => true);
  assert.equal(first.place, 1);
  assert.equal(first.queueSize, 2);
  assert.match(first.line, /Check queue #1 of 2/);
  assert.match(first.line, /from 60 verdicts/);
  assert.equal(etaMinutes(5, 3), null);
  const thin = queuePlace(list(prs, 5), prs[1], now, () => true);
  assert.match(thin.line, /no time estimate/);
});

test("a proof waiting on an open statement names that pull request and its age", () => {
  const statement = { pr: 10, id: "Gold", by: "sam", since: "2026-12-01T12:00:00.000Z", st: "review", kind: "statement" };
  const proof = { pr: 11, id: "Gold", by: "sam", since: "2026-12-09T11:00:00.000Z", kind: "proof" };
  const row = queuePlace(list([statement, proof]), proof, now, () => true);
  assert.match(row.blocker, /PR #10/);
  assert.match(row.blocker, /8 days/);
  assert.match(row.blocker, /manual review/);
  assert.equal(row.place, undefined);
  const catalogue = queuePlace(list([statement, proof]), proof, now, () => false);
  assert.equal(catalogue.blocker, undefined);
  assert.equal(catalogue.lane, "check");
});

test("merge and review lanes are ordered by filing time", () => {
  const older = { pr: 3, id: "C", by: "a", since: "2026-12-08T00:00:00.000Z", st: "verdict", kind: "statement" };
  const newer = { pr: 4, id: "D", by: "a", since: "2026-12-09T00:00:00.000Z", st: "verdict", kind: "proof" };
  const review = { pr: 5, id: "E", by: "a", since: "2026-12-01T00:00:00.000Z", st: "review", kind: "statement" };
  const rows = list([newer, older, review], 12);
  const second = queuePlace(rows, newer, now, () => true);
  assert.equal(second.place, 2);
  assert.match(second.line, /Merge queue #2 of 2/);
  const held = queuePlace(rows, review, now, () => true);
  assert.match(held.line, /Review queue #1 of 1/);
  assert.match(held.line, /No automatic time estimate/);
});

test("a rejected proof names a missing statement when no pull request is open", () => {
  const proof = {
    pr: 9, id: "Zed", by: "a", since: "2026-12-09T01:00:00.000Z", st: "rejected", kind: "proof",
    reason: "Zed has no Lean statement yet: send statements/Zed.lean first",
  };
  const row = queuePlace(list([proof]), proof, now, () => true);
  assert.match(row.blocker, /no open pull request/);
});
