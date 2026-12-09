// Unit tests of the D1 desk of the private biology preview (lib/deskd1.ts), on an in-memory SQLite database that stands
// in for D1. Handles and problem ids are EXAMPLES. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/deskd1.test.mjs   (Node 22.13+, node:sqlite)
import { test } from "node:test";
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import { d1Api, D1Refused } from "../lib/deskd1.ts";

/** The part of the D1 binding the desk uses, over node:sqlite. */
function fakeD1() {
  const db = new DatabaseSync(":memory:");
  const stmt = (sql, args = []) => ({
    bind: (...v) => stmt(sql, v),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => { const r = db.prepare(sql).run(...args); return { meta: { last_row_id: Number(r.lastInsertRowid) } }; },
  });
  return { prepare: (sql) => stmt(sql), batch: async (list) => Promise.all(list.map((s) => s.run())) };
}

test("claims hand out roles, reuse the lease, and keep the 10-lease cap", async () => {
  const db = fakeD1();
  const a = await d1Api(db, "claim3", { problem: "example-1", handle: "alice", agent: "test", ip_hash: null, points: 5 });
  assert.match(a.lease, /^[0-9a-f-]{36}$/);
  assert.equal(a.role, "lead");
  assert.deepEqual(a.team, []);
  assert.equal(a.board.items.length, 0);
  const again = await d1Api(db, "claim2", { problem: "example-1", handle: "alice", agent: "test", ip_hash: null, points: 5 });
  assert.equal(again.lease, a.lease);
  const b = await d1Api(db, "claim2", { problem: "example-1", handle: "bob", agent: "test", ip_hash: null, points: 5 });
  assert.equal(b.role, "checker");
  assert.equal(b.team.length, 1);
  for (let i = 2; i <= 10; i++) assert.ok((await d1Api(db, "claim", { problem: `example-${i}`, handle: "alice" })).lease);
  assert.deepEqual(await d1Api(db, "claim", { problem: "example-11", handle: "alice" }), { error: "too_many_leases", limit: 10 });
  assert.deepEqual(await d1Api(db, "claim", { problem: "x", handle: "bad handle" }), { error: "bad_handle" });
});

test("beats, notes, board and release", async () => {
  const db = fakeD1();
  const { lease } = await d1Api(db, "claim2", { problem: "example-b", handle: "carol", agent: "test" });
  const beat = await d1Api(db, "beat3", { lease, since: 0 });
  assert.equal(beat.ok, true);
  assert.equal(beat.problem, "example-b");
  assert.equal(beat.role, "lead");
  assert.deepEqual(await d1Api(db, "note", { lease, note: "short" }), { error: "note_too_short" });
  const n = await d1Api(db, "note", { lease, note: "TAKING: an example lemma about nothing in particular" });
  assert.equal(n.ok, true);
  const feed = await d1Api(db, "team_feed", { problem: "example-b" });
  assert.equal(feed.notes.length, 1);
  assert.equal(feed.last_note, n.id);

  const add = await d1Api(db, "board_op", { lease, op: "add", args: { items: [{ name: "step1", statement: "example statement" }, { name: "step2" }] } });
  assert.equal(add.added, 2);
  assert.equal((await d1Api(db, "board_op", { lease, op: "take", args: { item: 1 } })).ok, true);
  const done = await d1Api(db, "board_op", { lease, op: "done", args: { item: 1, proof: "theorem example : True := trivial -- example" } });
  assert.equal(done.ok, true);
  assert.equal(done.complete, false);
  assert.equal((await d1Api(db, "board_op", { lease, op: "dead", args: { item: 2, reason: "an example dead end" } })).ok, true);
  const board = await d1Api(db, "board", { problem: "example-b" });
  assert.equal(board.done, 1);
  assert.equal(board.dead, 1);
  assert.equal(board.complete, true);
  assert.equal((await d1Api(db, "bundle", { problem: "example-b" })).length, 1);
  const stats = await d1Api(db, "stats", {});
  assert.equal(stats.liveAgents, 1);

  // the lease's problem and handle (the one-lead rule), and the problem of a write (so the route marks it written)
  assert.deepEqual(await d1Api(db, "lease_info", { lease }), { problem: "example-b", handle: "carol", status: "active" });
  assert.deepEqual(await d1Api(db, "lease_info", { lease: "00000000-0000-0000-0000-000000000000" }), { error: "unknown_lease" });
  assert.equal((await d1Api(db, "board_op", { lease, op: "add", args: { items: [{ name: "step3" }] } })).problem, "example-b");
  // a plain-text board names its problem: it must be the lease's
  assert.deepEqual(await d1Api(db, "board_op", { lease, op: "add", args: { problem: "example-other", items: [{ name: "x" }] } }), { error: "wrong_problem", problem: "example-b" });
  assert.equal((await d1Api(db, "board_op", { lease, op: "add", args: { problem: "example-b", items: [{ name: "measure-the-tail", statement: "EXAMPLE sub-task" }] } })).added, 1);

  assert.deepEqual(await d1Api(db, "release", { lease, reason: "submitted" }), { ok: true, problem: "example-b" });
  assert.deepEqual(await d1Api(db, "release", { lease, reason: "submitted" }), { error: "not_active" });
  assert.deepEqual(await d1Api(db, "beat2", { lease, since: 0 }), { stop: true, status: "submitted" });
  const ev = await d1Api(db, "events", { problem: "example-b" });
  assert.deepEqual(ev.map((e) => e.kind).slice(0, 1), ["submit"]);
  assert.deepEqual(await d1Api(db, "beat", { lease: "00000000-0000-0000-0000-000000000000" }), { error: "unknown_lease" });
});

test("unknown functions are refused, empty reads answer empty", async () => {
  const db = fakeD1();
  await assert.rejects(d1Api(db, "register_reduction", {}), D1Refused);
  assert.deepEqual(await d1Api(db, "solved", {}), []);
  assert.deepEqual(await d1Api(db, "graveyard", {}), { recent: [], byProblem: [] });
});
