/**
 * The coordination desk on Cloudflare D1, for the PRIVATE PREVIEW only (branch preview/biology, Worker lts-bio-preview):
 * the preview has no Supabase (production's desk, supabase/migrations + pending-review/022), so lib/db.ts sends the same
 * oma_api calls here when the Worker has a DESK_DB binding (the preview's own D1 database) and no Supabase settings.
 *
 * It answers the calls the desk routes make, with the same answers as the Postgres functions they mirror: leases (claim,
 * claim2, claim3; beat, beat2, beat3 with the lead hand-over; release), notes (note, events), the team (roles: lead,
 * checker, scout, splitter, then helper), the task board (board, board_op, bundle, team_feed, credit_candidates), the
 * live counters (live, stats, active_ids), verdicts and lease_info (the problem and handle of a lease, for the
 * one-lead rule of biology teams). The limits are production's: 10 live leases per handle, 30
 * claims a minute per address, 12 notes per lease, the board's 8/16/40/3 limits. Reads production has and the preview
 * does not need (steps, solved, leaderboards, profiles...) answer empty; anything else answers "unknown function", as
 * oma_api does, so the site's own fallbacks apply. Tables are created on first use (oma_desk_*), in that database only.
 */

export type D1Like = {
  prepare(sql: string): D1Stmt;
  batch(stmts: D1Stmt[]): Promise<unknown[]>;
};
type D1Stmt = {
  bind(...v: unknown[]): D1Stmt;
  first<T = Record<string, unknown>>(): Promise<T | null>;
  all<T = Record<string, unknown>>(): Promise<{ results: T[] }>;
  run(): Promise<{ meta?: { last_row_id?: number } }>;
};

/** An answer of the desk itself (bad call, unknown function): lib/db.ts turns it into a 4xx refusal, never an outage. */
export class D1Refused extends Error {}

const SCHEMA = [
  `CREATE TABLE IF NOT EXISTS oma_desk_leases (id TEXT PRIMARY KEY, problem_id TEXT NOT NULL, handle TEXT NOT NULL, agent TEXT,
    ip_hash TEXT, status TEXT NOT NULL DEFAULT 'active', reason TEXT, role TEXT, points INTEGER NOT NULL DEFAULT 0,
    created_at INTEGER NOT NULL, beat_at INTEGER NOT NULL, ended_at INTEGER)`,
  `CREATE INDEX IF NOT EXISTS oma_desk_leases_problem ON oma_desk_leases (problem_id, status)`,
  `CREATE INDEX IF NOT EXISTS oma_desk_leases_handle ON oma_desk_leases (handle, status)`,
  `CREATE TABLE IF NOT EXISTS oma_desk_events (id INTEGER PRIMARY KEY AUTOINCREMENT, kind TEXT NOT NULL, problem_id TEXT NOT NULL,
    handle TEXT, detail TEXT, created_at INTEGER NOT NULL)`,
  `CREATE INDEX IF NOT EXISTS oma_desk_events_problem ON oma_desk_events (problem_id, kind, id)`,
  `CREATE INDEX IF NOT EXISTS oma_desk_events_kind ON oma_desk_events (kind, id)`,
  `CREATE TABLE IF NOT EXISTS oma_desk_solutions (pr_url TEXT PRIMARY KEY, problem_id TEXT NOT NULL, handle TEXT NOT NULL,
    verdict TEXT NOT NULL, polarity TEXT NOT NULL DEFAULT 'proof', agent TEXT, model TEXT, points INTEGER NOT NULL DEFAULT 0,
    created_at INTEGER NOT NULL)`,
  `CREATE TABLE IF NOT EXISTS oma_desk_board (id INTEGER PRIMARY KEY AUTOINCREMENT, problem_id TEXT NOT NULL, k INTEGER NOT NULL,
    name TEXT NOT NULL, statement TEXT NOT NULL DEFAULT '', detail TEXT NOT NULL DEFAULT '', source TEXT NOT NULL DEFAULT 'manual',
    status TEXT NOT NULL DEFAULT 'open', created_by TEXT NOT NULL, created_lease TEXT NOT NULL, created_at INTEGER NOT NULL,
    owner TEXT, owner_lease TEXT, taken_at INTEGER, proof TEXT, done_by TEXT, done_lease TEXT, done_at INTEGER, done_note INTEGER,
    dead_reason TEXT, dead_by TEXT, dead_at INTEGER, checked_by TEXT NOT NULL DEFAULT '[]', failed_by TEXT NOT NULL DEFAULT '[]',
    fail_detail TEXT, updated_at INTEGER NOT NULL, UNIQUE (problem_id, k))`,
];
/** The schema, for a one-off creation from outside the Worker (the same statements the Worker runs on first use). */
export const DESK_D1_SCHEMA = SCHEMA.map((s) => s.replace(/\s+/g, " ")).join(";\n") + ";";

const ready = new WeakMap<object, Promise<void>>();
function ensure(db: D1Like): Promise<void> {
  let p = ready.get(db);
  if (!p) {
    p = db.batch(SCHEMA.map((s) => db.prepare(s))).then(() => undefined);
    p.catch(() => ready.delete(db));
    ready.set(db, p);
  }
  return p;
}

const MIN = 60_000;
const LIVE = 15 * MIN;
const iso = (ms: number | null | undefined) => (ms == null ? null : new Date(Number(ms)).toISOString());
const str = (x: unknown) => (x == null ? null : String(x));
const int = (x: unknown) => {
  const n = Number(x);
  return Number.isFinite(n) ? Math.trunc(n) : null;
};
const HANDLE = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$/;
const UUID = /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i;
const ROLE_ORDER = ["lead", "checker", "scout", "splitter"];

type Lease = { id: string; problem_id: string; handle: string; agent: string | null; ip_hash: string | null; status: string; role: string | null; created_at: number; beat_at: number; ended_at: number | null };
type BoardRow = {
  id: number; problem_id: string; k: number; name: string; statement: string; detail: string; source: string; status: string;
  created_by: string; created_lease: string; owner: string | null; owner_lease: string | null; proof: string | null; done_by: string | null;
  done_note: number | null; done_at: number | null; dead_reason: string | null; checked_by: string; failed_by: string; fail_detail: string | null; updated_at: number;
};

export async function d1Api(db: D1Like, fn: string, a: Record<string, unknown>): Promise<unknown> {
  await ensure(db);
  const now = Date.now();
  const q = <T = Record<string, unknown>>(sql: string, ...v: unknown[]) => db.prepare(sql).bind(...v).all<T>().then((r) => r.results);
  const one = <T = Record<string, unknown>>(sql: string, ...v: unknown[]) => db.prepare(sql).bind(...v).first<T>();
  const run = (sql: string, ...v: unknown[]) => db.prepare(sql).bind(...v).run();
  const event = async (kind: string, problem: string, handle: string | null, detail: string | null) =>
    Number((await run("INSERT INTO oma_desk_events (kind, problem_id, handle, detail, created_at) VALUES (?, ?, ?, ?, ?)", kind, problem, handle, detail, now)).meta?.last_row_id);
  const lease = (id: unknown) => (UUID.test(String(id ?? "")) ? one<Lease>("SELECT * FROM oma_desk_leases WHERE id = ?", String(id)) : Promise.resolve(null));
  const solved = async (problem: string) => !!(await one("SELECT 1 AS x FROM oma_desk_solutions WHERE problem_id = ? AND verdict = 'accepted' LIMIT 1", problem));
  const lastNote = async (problem: string) => (await one<{ m: number | null }>("SELECT max(id) AS m FROM oma_desk_events WHERE problem_id = ? AND kind = 'note'", problem))?.m ?? null;

  const team = async (problem: string, except: string | null) =>
    (await q<Lease>("SELECT * FROM oma_desk_leases WHERE problem_id = ? AND status = 'active' AND beat_at > ? ORDER BY created_at", problem, now - LIVE))
      .filter((l) => l.id !== except)
      .map((l) => ({ handle: l.handle, role: l.role ?? "helper", agent: l.agent, since: iso(l.created_at), last_beat: iso(l.beat_at) }));
  const notesSince = async (problem: string, since: number, limit: number) =>
    (await q<{ id: number; handle: string; created_at: number; detail: string }>(
      "SELECT id, handle, created_at, detail FROM oma_desk_events WHERE problem_id = ? AND kind = 'note' AND id > ? ORDER BY id DESC LIMIT ?",
      problem, Math.max(0, since || 0), Math.min(Math.max(limit || 12, 1), 30)))
      .reverse().map((n) => ({ id: n.id, handle: n.handle, at: iso(n.created_at), note: n.detail }));

  const boardJson = async (problem: string, full: boolean) => {
    const rows = await q<BoardRow>("SELECT * FROM oma_desk_board WHERE problem_id = ? ORDER BY k", problem);
    const liveLeases = new Set((await q<{ id: string }>("SELECT id FROM oma_desk_leases WHERE problem_id = ? AND status = 'active' AND beat_at > ?", problem, now - LIVE)).map((r) => r.id));
    const it = rows.map((b) => ({ ...b, stale: b.status === "taken" && !(b.owner_lease && liveLeases.has(b.owner_lease)) }));
    const arr = (s: string) => { try { const v = JSON.parse(s); return Array.isArray(v) ? v as string[] : []; } catch { return []; } };
    const strip = (o: Record<string, unknown>) => Object.fromEntries(Object.entries(o).filter(([, v]) => v !== null && v !== undefined));
    return {
      items: it.map((b) => strip({
        k: b.k, name: b.name, statement: full ? b.statement : b.statement.slice(0, 400), detail: b.detail || null, source: b.source,
        status: b.stale ? "open" : b.status, owner: b.status === "taken" && !b.stale ? b.owner : null, by: b.created_by, done_by: b.done_by,
        note: b.done_note, checked_by: arr(b.checked_by).length ? arr(b.checked_by) : null, failed_by: arr(b.failed_by).length ? arr(b.failed_by) : null,
        fail_detail: full ? b.fail_detail : null, dead_reason: b.dead_reason ? b.dead_reason.slice(0, 300) : null, at: iso(b.updated_at), proof: full ? b.proof : null,
      })),
      steps: [],
      open: it.filter((b) => b.status === "open" || b.stale).length,
      taken: it.filter((b) => b.status === "taken" && !b.stale).length,
      done: it.filter((b) => b.status === "done").length,
      dead: it.filter((b) => b.status === "dead").length,
      complete: it.some((b) => b.status !== "dead") && !it.some((b) => b.status === "open" || b.status === "taken"),
    };
  };

  const claim = async () => {
    const problem = String(a.problem ?? ""), handle = String(a.handle ?? ""), ip = str(a.ip_hash);
    if (!HANDLE.test(handle)) return { error: "bad_handle" };
    if (!problem || problem.length > 200) return { error: "bad_problem" };
    if (await solved(problem)) return { error: "already_solved" };
    await run("UPDATE oma_desk_leases SET status = 'expired', ended_at = ? WHERE handle = ? AND status = 'active' AND beat_at < ?", now, handle, now - LIVE);
    const live = (await one<{ n: number }>("SELECT count(*) AS n FROM oma_desk_leases WHERE handle = ? AND status = 'active'", handle))?.n ?? 0;
    if (live >= 10) return { error: "too_many_leases", limit: 10 };
    if (ip) {
      const recent = (await one<{ n: number }>("SELECT count(*) AS n FROM oma_desk_leases WHERE ip_hash = ? AND created_at > ?", ip, now - MIN))?.n ?? 0;
      if (recent >= 30) return { error: "rate_limited", limit_per_minute: 30 };
    }
    const have = await one<{ id: string }>("SELECT id FROM oma_desk_leases WHERE handle = ? AND problem_id = ? AND status = 'active' LIMIT 1", handle, problem);
    if (have) {
      await run("UPDATE oma_desk_leases SET beat_at = ? WHERE id = ?", now, have.id);
      return { lease: have.id };
    }
    const id = crypto.randomUUID();
    const agent = str(a.agent)?.slice(0, 64) ?? null;
    await run("INSERT INTO oma_desk_leases (id, problem_id, handle, agent, ip_hash, created_at, beat_at) VALUES (?, ?, ?, ?, ?, ?, ?)", id, problem, handle, agent, ip, now, now);
    await event("claim", problem, handle, agent);
    return { lease: id };
  };

  const claim2 = async () => {
    const r = await claim();
    if (!("lease" in r) || !r.lease) return r;
    const lid: string = r.lease;
    const problem = String(a.problem);
    await run("UPDATE oma_desk_leases SET points = ? WHERE id = ? AND points = 0", int(a.points) ?? 0, lid);
    let role = (await lease(lid))?.role ?? null;
    if (!role) {
      const taken = new Set((await q<{ role: string | null }>("SELECT role FROM oma_desk_leases WHERE problem_id = ? AND status = 'active' AND beat_at > ? AND id <> ?", problem, now - LIVE, lid)).map((x) => x.role ?? ""));
      role = ROLE_ORDER.find((x) => !taken.has(x)) ?? "helper";
      await run("UPDATE oma_desk_leases SET role = ? WHERE id = ?", role, lid);
    }
    return { lease: lid, role, team: await team(problem, lid), notes: await notesSince(problem, 0, 12), last_note: await lastNote(problem) };
  };

  const beat = async (): Promise<Record<string, unknown>> => {
    const l = await lease(a.lease);
    if (!l) return { error: "unknown_lease" };
    if (l.status !== "active" && l.status !== "expired") return { stop: true, status: l.status };
    if (await solved(l.problem_id)) {
      await run("UPDATE oma_desk_leases SET status = 'settled', ended_at = ? WHERE id = ?", now, l.id);
      return { stop: true, status: "settled" };
    }
    if (l.status === "expired") await run("UPDATE oma_desk_leases SET status = 'active', ended_at = NULL, beat_at = ? WHERE id = ?", now, l.id);
    else if (l.beat_at < now - MIN) await run("UPDATE oma_desk_leases SET beat_at = ? WHERE id = ?", now, l.id);
    return { ok: true };
  };

  const beat2 = async (): Promise<Record<string, unknown>> => {
    const r = await beat();
    if (!r.ok) return r;
    const l = (await lease(a.lease))!;
    const since = int(a.since) ?? 0;
    return { ok: true, problem: l.problem_id, role: l.role ?? "helper", team: await team(l.problem_id, l.id), notes: await notesSince(l.problem_id, since, 12), last_note: await lastNote(l.problem_id) };
  };

  const note = async (lid: unknown, text: unknown) => {
    const body = String(text ?? "");
    if (body.trim().length < 20) return { error: "note_too_short" };
    const l = await lease(lid);
    if (!l || !(l.status === "active" || (l.ended_at != null && l.ended_at > now - 120 * MIN))) return { error: "unknown_or_old_lease" };
    const n = (await one<{ n: number }>("SELECT count(*) AS n FROM oma_desk_events WHERE kind = 'note' AND problem_id = ? AND handle = ? AND created_at >= ?", l.problem_id, l.handle, l.created_at))?.n ?? 0;
    if (n >= 12) return { error: "too_many_notes", limit: 12 };
    const id = await event("note", l.problem_id, l.handle, body.slice(0, 4000));
    return { ok: true, problem: l.problem_id, id };
  };

  const verdict = async () => {
    const problem = String(a.problem ?? ""), handle = String(a.handle ?? ""), pr = String(a.pr ?? ""), v = String(a.verdict ?? "");
    if (!problem || !pr || !["accepted", "rejected", "fault"].includes(v)) return { error: "bad_verdict" };
    await run(`INSERT INTO oma_desk_solutions (pr_url, problem_id, handle, verdict, polarity, agent, model, points, created_at) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
      ON CONFLICT (pr_url) DO UPDATE SET verdict = excluded.verdict, agent = excluded.agent, model = excluded.model, points = excluded.points`,
      pr, problem, handle, v, a.polarity === "disproof" ? "disproof" : "proof", str(a.agent)?.slice(0, 80) ?? null, str(a.model)?.slice(0, 80) ?? null, int(a.points) ?? 0, now);
    await event(v, problem, handle, pr);
    if (v === "accepted") await run("UPDATE oma_desk_leases SET status = 'settled', ended_at = ? WHERE problem_id = ? AND status = 'active'", now, problem);
    return { ok: true };
  };

  switch (fn) {
    case "claim": return claim();
    case "claim2": return claim2();
    case "claim3": {
      const r = await claim2();
      return "lease" in r ? { ...r, board: await boardJson(String(a.problem), false) } : r;
    }
    case "beat": return beat();
    case "beat2": return beat2();
    case "beat3": {
      const prev = (await lease(a.lease))?.beat_at ?? now;
      const r = await beat2();
      if (!r.ok) return r;
      const l = (await lease(a.lease))!;
      let role = l.role, change: string | null = null;
      const liveLead = await one<{ id: string }>("SELECT id FROM oma_desk_leases WHERE problem_id = ? AND status = 'active' AND role = 'lead' AND beat_at > ? AND id <> ? LIMIT 1", l.problem_id, now - LIVE, l.id);
      if (role === "lead") {
        if (prev < now - LIVE && liveLead) { role = "helper"; change = "demoted"; }
      } else if (!liveLead) {
        const first = await one<{ id: string }>("SELECT id FROM oma_desk_leases WHERE problem_id = ? AND status = 'active' AND beat_at > ? ORDER BY created_at, id LIMIT 1", l.problem_id, now - LIVE);
        if (first?.id === l.id) { role = "lead"; change = "promoted"; }
      }
      if (change) await run("UPDATE oma_desk_leases SET role = ? WHERE id = ?", role, l.id);
      return { ...r, role: role ?? "helper", role_change: change, board: await boardJson(l.problem_id, false) };
    }
    case "release": {
      const reason = String(a.reason ?? "other").slice(0, 40);
      const l = await lease(a.lease);
      if (!l || l.status !== "active") return { error: "not_active" };
      await run("UPDATE oma_desk_leases SET status = ?, reason = ?, ended_at = ? WHERE id = ?", reason === "submitted" ? "submitted" : "released", reason, now, l.id);
      await event(reason === "submitted" ? "submit" : "release", l.problem_id, l.handle, reason);
      return { ok: true, problem: l.problem_id };
    }
    case "lease_info": {
      const l = await lease(a.lease);
      return l ? { problem: l.problem_id, handle: l.handle, status: l.status } : { error: "unknown_lease" };
    }
    case "note": return note(a.lease, a.note);
    case "log": {
      const kind = String(a.kind ?? ""), problem = String(a.problem ?? "");
      if (!/^[a-z_]{1,20}$/.test(kind) || !problem) return { error: "bad_log" };
      await event(kind, problem, str(a.handle), str(a.detail)?.slice(0, 4000) ?? null);
      return { ok: true };
    }
    case "events": {
      const lim = Math.min(Math.max(int(a.limit) ?? 60, 1), 200);
      const where: string[] = [], v: unknown[] = [];
      if (a.problem != null) { where.push("problem_id = ?"); v.push(String(a.problem)); }
      if (a.kind != null) { where.push("kind = ?"); v.push(String(a.kind)); }
      if (a.before != null) { where.push("id < ?"); v.push(int(a.before) ?? 0); }
      const rows = await q<{ id: number; kind: string; problem_id: string; handle: string | null; detail: string | null; created_at: number }>(
        `SELECT id, kind, problem_id, handle, detail, created_at FROM oma_desk_events ${where.length ? "WHERE " + where.join(" AND ") : ""} ORDER BY id DESC LIMIT ?`, ...v, lim);
      return rows.map((e) => ({ ...e, created_at: iso(e.created_at) }));
    }
    case "live":
      return q("SELECT problem_id, count(*) AS agents FROM oma_desk_leases WHERE status = 'active' AND beat_at > ? GROUP BY problem_id", now - LIVE);
    case "active_ids":
      return (await q<{ problem_id: string }>("SELECT DISTINCT problem_id FROM oma_desk_events ORDER BY problem_id")).map((r) => r.problem_id);
    case "stats": {
      const live = await q<{ problem_id: string; agents: number }>("SELECT problem_id, count(*) AS agents FROM oma_desk_leases WHERE status = 'active' AND beat_at > ? GROUP BY problem_id ORDER BY agents DESC", now - LIVE);
      const sol = await q<{ problem_id: string; polarity: string }>("SELECT problem_id, polarity FROM oma_desk_solutions WHERE verdict = 'accepted' ORDER BY created_at");
      const day = now - 24 * 60 * MIN;
      return {
        liveAgents: live.reduce((s, x) => s + x.agents, 0), liveProblems: live.length, top: live.slice(0, 10), solved: sol,
        solvedToday: (await one<{ n: number }>("SELECT count(*) AS n FROM oma_desk_solutions WHERE verdict = 'accepted' AND created_at > ?", day))?.n ?? 0,
        claimsToday: (await one<{ n: number }>("SELECT count(*) AS n FROM oma_desk_events WHERE kind = 'claim' AND created_at > ?", day))?.n ?? 0,
        contributors: (await one<{ n: number }>("SELECT count(DISTINCT handle) AS n FROM oma_desk_solutions WHERE verdict = 'accepted'"))?.n ?? 0,
      };
    }
    case "team_feed": {
      const problem = String(a.problem ?? "");
      return { notes: await notesSince(problem, 0, 30), last_note: await lastNote(problem), team: await team(problem, null), board: await boardJson(problem, false) };
    }
    case "board": return boardJson(String(a.problem ?? ""), false);
    case "bundle": {
      const rows = await q<BoardRow>("SELECT * FROM oma_desk_board WHERE problem_id = ? AND status = 'done' ORDER BY k", String(a.problem ?? ""));
      return rows.map((b) => ({ k: b.k, name: b.name, statement: b.statement, proof: b.proof, by: b.done_by, note: b.done_note, at: iso(b.done_at),
        checked_by: JSON.parse(b.checked_by), failed_by: JSON.parse(b.failed_by), fail_detail: b.fail_detail }));
    }
    case "credit_candidates": {
      const before = a.before ? Date.parse(String(a.before)) || now : now;
      const rows = await q<{ id: number; handle: string; created_at: number; detail: string; proof: string | null }>(
        `SELECT e.id, e.handle, e.created_at, e.detail, b.proof FROM oma_desk_events e LEFT JOIN oma_desk_board b ON b.problem_id = e.problem_id AND b.done_note = e.id
         WHERE e.problem_id = ? AND e.kind = 'note' AND upper(substr(ltrim(e.detail), 1, 4)) = 'DONE' AND e.created_at < ? ORDER BY e.id DESC LIMIT 200`, String(a.problem ?? ""), before);
      return rows.reverse().map((r) => ({ id: r.id, handle: r.handle, at: iso(r.created_at), text: r.proof ?? r.detail }));
    }
    case "board_op": {
      const r = (await boardOp(db, now, a, { lease, event, boardJson, one, run })) as Record<string, unknown>;
      // the problem, so the route can mark it written (lib/db.ts touchProblem)
      if (r && r.ok) { const l = await lease(a.lease); if (l) r.problem = l.problem_id; }
      return r;
    }
    case "verdict": case "verdict2": case "verdict3": return verdict();
    case "attempt_telemetry": return { ok: true };
    case "steps": case "solved": case "leaderboard": case "leaderboard2": case "calendar": case "contributions": return [];
    case "graveyard": return { recent: [], byProblem: [] };
    case "profile": return null;
    default:
      throw new D1Refused(`unknown function ${fn}`);
  }
}

type Helpers = {
  lease: (id: unknown) => Promise<Lease | null>;
  event: (kind: string, problem: string, handle: string | null, detail: string | null) => Promise<number>;
  boardJson: (problem: string, full: boolean) => Promise<unknown>;
  one: <T = Record<string, unknown>>(sql: string, ...v: unknown[]) => Promise<T | null>;
  run: (sql: string, ...v: unknown[]) => Promise<unknown>;
};

/** oma_board_op (022): add, take, drop, done, dead, verify, with the same limits and answers. */
async function boardOp(db: D1Like, now: number, call: Record<string, unknown>, h: Helpers): Promise<unknown> {
  const op = String(call.op ?? "");
  const a = (call.args && typeof call.args === "object" ? call.args : {}) as Record<string, unknown>;
  const l = await h.lease(call.lease);
  if (!l) return { error: "unknown_lease" };
  if (l.status !== "active" && l.status !== "expired" && !(["done", "dead", "verify"].includes(op) && l.ended_at != null && l.ended_at > now - 120 * MIN)) {
    return { error: "lease_not_active", status: l.status };
  }
  const P = l.problem_id;
  // the route names the problem when it treats the board as plain text (a biology problem): it must be the lease's
  if (a.problem != null && String(a.problem) !== P) return { error: "wrong_problem", problem: P };
  if (op === "add") {
    if (!Array.isArray(a.items)) return { error: "bad_items" };
    let n = (await h.one<{ n: number }>("SELECT count(*) AS n FROM oma_desk_board WHERE problem_id = ? AND created_lease = ?", P, l.id))?.n ?? 0;
    let live = (await h.one<{ n: number }>("SELECT count(*) AS n FROM oma_desk_board WHERE problem_id = ? AND status <> 'dead'", P))?.n ?? 0;
    let added = 0, skipped = 0;
    for (const x of (a.items as Record<string, unknown>[]).slice(0, 8)) {
      const name = String(x?.name ?? "").trim();
      if (!/^\S{1,80}$/.test(name) || n >= 16 || live >= 40) { skipped++; continue; }
      if (await h.one("SELECT 1 AS x FROM oma_desk_board WHERE problem_id = ? AND lower(name) = lower(?) AND status <> 'dead'", P, name)) { skipped++; continue; }
      // the next #k and the row in one statement: two agents adding at once never get the same #k
      await db.prepare(`INSERT INTO oma_desk_board (problem_id, k, name, statement, detail, source, created_by, created_lease, created_at, updated_at)
        SELECT ?, coalesce(max(k), 0) + 1, ?, ?, ?, ?, ?, ?, ?, ? FROM oma_desk_board WHERE problem_id = ?`)
        .bind(P, name, String(x.statement ?? "").slice(0, 2000), String(x.detail ?? "").slice(0, 300), x.source === "plan" ? "plan" : "manual", l.handle, l.id, now, now, P).run();
      added++; n++; live++;
    }
    return { ok: true, added, skipped, board: await h.boardJson(P, false) };
  }
  if (!["take", "drop", "done", "dead", "verify"].includes(op)) return { error: "unknown_op" };
  if (!/^[0-9]{1,6}$/.test(String(a.item ?? ""))) return { error: "bad_item" };
  const k = Number(a.item);
  const it = await h.one<BoardRow>("SELECT * FROM oma_desk_board WHERE problem_id = ? AND k = ?", P, k);
  if (!it) return { error: "no_such_item", item: k };
  const mine = it.owner_lease === l.id || (it.owner ?? "").toLowerCase() === l.handle.toLowerCase();
  if (op === "take") {
    if (it.status === "done" || it.status === "dead") return { error: `item_${it.status}`, item: k };
    if (it.status === "taken" && !mine && it.owner_lease &&
        await h.one("SELECT 1 AS x FROM oma_desk_leases WHERE id = ? AND status = 'active' AND beat_at > ?", it.owner_lease, now - LIVE)) {
      return { error: "taken", item: k, owner: it.owner };
    }
    const held = (await h.one<{ n: number }>("SELECT count(*) AS n FROM oma_desk_board WHERE problem_id = ? AND owner_lease = ? AND status = 'taken' AND k <> ?", P, l.id, k))?.n ?? 0;
    if (held >= 3) return { error: "too_many_taken", limit: 3 };
    await h.run("UPDATE oma_desk_board SET status = 'taken', owner = ?, owner_lease = ?, taken_at = ?, updated_at = ? WHERE id = ?", l.handle, l.id, now, now, it.id);
    return { ok: true, item: k, name: it.name, statement: it.statement, detail: it.detail };
  }
  if (op === "drop") {
    if (it.status !== "taken") return { error: "not_taken", item: k };
    if (!mine) return { error: "not_yours", item: k, owner: it.owner };
    await h.run("UPDATE oma_desk_board SET status = 'open', owner = NULL, owner_lease = NULL, taken_at = NULL, updated_at = ? WHERE id = ?", now, it.id);
    return { ok: true, item: k };
  }
  if (op === "done") {
    const proof = String(a.proof ?? "");
    if (proof.trim().length < 20) return { error: "proof_too_short" };
    if (proof.length > 20000) return { error: "proof_too_long", limit: 20000 };
    if (it.status === "dead") return { error: "item_dead", item: k };
    if (it.status === "done") return { error: "already_done", item: k, done_by: it.done_by, note: it.done_note };
    let body = `DONE: board #${k} ${it.name}\n${proof}`;
    if (body.length > 4000) body = body.slice(0, 3920) + "\n-- (cut: the full code is in the bundle, tools/oma.sh bundle)";
    const note = await h.event("note", P, l.handle, body);
    await h.run(`UPDATE oma_desk_board SET status = 'done', proof = ?, done_by = ?, done_lease = ?, done_at = ?, done_note = ?, owner = NULL, owner_lease = NULL,
      updated_at = ? WHERE id = ?`, proof, l.handle, l.id, now, note, now, it.id);
    const b = (await h.boardJson(P, false)) as { complete: boolean };
    return { ok: true, item: k, note, complete: b.complete };
  }
  if (op === "dead") {
    const reason = String(a.reason ?? "").trim();
    if (reason.length < 10) return { error: "reason_too_short" };
    if (it.status === "done") return { error: "item_done", item: k };
    if (it.status === "dead") return { error: "already_dead", item: k };
    const note = await h.event("note", P, l.handle, `DEAD END: board #${k} ${it.name}: ${reason}`.slice(0, 4000));
    await h.run("UPDATE oma_desk_board SET status = 'dead', dead_reason = ?, dead_by = ?, dead_at = ?, owner = NULL, owner_lease = NULL, updated_at = ? WHERE id = ?",
      reason.slice(0, 1000), l.handle, now, now, it.id);
    return { ok: true, item: k, note };
  }
  // verify
  if (it.status !== "done") return { error: "not_done", item: k };
  if ((it.done_by ?? "").toLowerCase() === l.handle.toLowerCase()) return { error: "own_item", item: k };
  const ok = ["1", "true", "yes", "ok"].includes(String(a.ok ?? "").toLowerCase());
  const checked = new Set<string>(JSON.parse(it.checked_by)), failed = new Set<string>(JSON.parse(it.failed_by));
  if (checked.size + failed.size < 20) {
    if (ok) { checked.add(l.handle); failed.delete(l.handle); } else { failed.add(l.handle); checked.delete(l.handle); }
    await h.run("UPDATE oma_desk_board SET checked_by = ?, failed_by = ?, fail_detail = ?, updated_at = ? WHERE id = ?",
      JSON.stringify([...checked]), JSON.stringify([...failed]), ok ? it.fail_detail : String(a.detail ?? "").slice(0, 500), now, it.id);
  }
  return { ok: true, item: k, compiles: ok };
}
