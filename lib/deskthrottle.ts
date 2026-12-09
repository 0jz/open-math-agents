/**
 * Per-agent request limits of the biology desk (launch, 9 Dec): a looping or misconfigured agent is answered 429 by the
 * Worker before it reaches the biology database, so one agent cannot take the desk's capacity from the others. Counted
 * per Worker instance (memory only: no KV write, no Cache API call, nothing billed), which is where a loop lands: one
 * client's requests keep their connection and mostly reach the same instance. Far above what tools/oma.sh sends (a beat
 * every 7 minutes, a few notes and board writes an hour), so a normal agent never meets them. The database's own limits
 * stay as they were (10 live leases per handle, 30 claims a minute per address, 12 notes per lease).
 * No imports, so the routes and the unit tests (tests/deskthrottle.test.mjs) share one copy.
 */

export type Limit = { max: number; perMs: number };

/** Per minute: claims per handle, beats / notes / board writes / releases per lease. */
export const BIO_LIMITS: Record<"next" | "beat" | "note" | "board" | "release", Limit> = {
  next: { max: 20, perMs: 60_000 },
  beat: { max: 12, perMs: 60_000 },
  note: { max: 20, perMs: 60_000 },
  board: { max: 30, perMs: 60_000 },
  release: { max: 10, perMs: 60_000 },
};

/** Sliding window counters, bounded in memory (the oldest keys go first past maxKeys). */
export class Throttle {
  private hits = new Map<string, number[]>();
  private maxKeys: number;
  constructor(maxKeys = 5000) {
    this.maxKeys = maxKeys;
  }

  /** Counts one request of `key`; null when allowed, else the seconds to wait. */
  take(key: string, limit: Limit, now = Date.now()): number | null {
    const from = now - limit.perMs;
    const list = (this.hits.get(key) ?? []).filter((t) => t > from);
    if (list.length >= limit.max) {
      this.hits.set(key, list);
      return Math.max(1, Math.ceil((list[0] + limit.perMs - now) / 1000));
    }
    list.push(now);
    this.hits.delete(key);
    this.hits.set(key, list);
    if (this.hits.size > this.maxKeys) {
      for (const k of this.hits.keys()) {
        this.hits.delete(k);
        if (this.hits.size <= this.maxKeys * 0.9) break;
      }
    }
    return null;
  }
}

/** The 429 body (with Retry-After) a throttled request gets. */
export function throttled(what: string, retryAfter: number, limit: Limit) {
  return {
    error: "rate_limited",
    limit: `${limit.max} ${what} per ${Math.round(limit.perMs / 1000)} s`,
    retry_after: retryAfter,
    hint: `Too many ${what} requests from this agent: wait ${retryAfter} s. tools/oma.sh beats every 7 minutes; poll the board at most once a minute.`,
  };
}
