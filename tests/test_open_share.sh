#!/usr/bin/env bash
# tools/batch_lib.sh shared_open_batches: one job lists the open batches for all (list_open_batches, stubbed here) and
# shares the list as a tag; the others take it with git. Against a local bare repository as GitHub. Checks: the first
# job lists and publishes; another job takes the fresh list without listing; a stale list and another job's lock: the
# stale list (under BATCH_LIST_SHARE_MAX) is taken; a lock and no young list: the new list is awaited, or listed here
# when none comes; a list failing its checks is not taken; unreadable tags, an unwritable lock, BATCH_LIST_SHARE=0:
# listed here, as before; the lister deletes old tags but the newest list; a failed listing returns 1.
# Run: bash tests/test_open_share.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export REPO=o/r BATCH_LIST_SHARE_POLL=1 GIT_TERMINAL_PROMPT=0 GIT_CONFIG_GLOBAL=/dev/null
unset GH_TOKEN
source "$here/tools/batch_lib.sh"
git init -q --bare "$T/origin.git"
mkws() { git init -q "$1" && git -C "$1" remote add origin "$T/origin.git"; }
mkws "$T/ws1"; mkws "$T/ws2"; mkws "$T/ws3"
# the stub: lists $T/fixture (and .paths), counts its calls; $T/listfail makes it fail
printf '101 alice 2026-12-01T00:00:00Z\n205 bob 2026-12-02T00:00:00Z\n' > "$T/fixture"
printf '101\tproofs/a.lean\n205\tproofs/b.lean\n' > "$T/fixture.paths"
echo 0 > "$T/calls"
list_open_batches() {
  echo $(( $(cat "$T/calls") + 1 )) > "$T/calls"
  [[ -f $T/listfail ]] && { : > "$1"; : > "$1.paths"; return 1; }
  cp "$T/fixture" "$1" && cp "$T/fixture.paths" "$1.paths"
}
calls() { cat "$T/calls"; }
tags() { git -C "$T/origin.git" for-each-ref --format='%(refname)' 'refs/tags/oma-open-batches/'; }
put_list() {  # $1 at, $2 meta override (optional): a list published as another job would
  local ws=$T/ws3; WS=$ws OPEN_LIST_AT=$1
  cp "$T/fixture" "$T/put" && cp "$T/fixture.paths" "$T/put.paths"
  if [[ -n ${2:-} ]]; then
    q=$(git -C "$ws" hash-object -w "$T/put"); p=$(git -C "$ws" hash-object -w "$T/put.paths")
    m=$(printf '%s\n' "$2" | git -C "$ws" hash-object -w --stdin)
    tr=$(printf '100644 blob %s\tmeta\n100644 blob %s\tpaths\n100644 blob %s\tqueue\n' "$m" "$p" "$q" | git -C "$ws" mktree)
    c=$(git -C "$ws" -c user.name=t -c user.email=t@t commit-tree "$tr" -m x); git -C "$ws" push -q origin "$c:refs/tags/oma-open-batches/list/$1"
  else _sob_publish "$T/put" 2>/dev/null; fi
}
put_lock() { local ws=$T/ws3 e c; e=$(git -C "$ws" hash-object -t tree -w /dev/null); c=$(git -C "$ws" -c user.name=t -c user.email=t@t commit-tree "$e" -m lock)
  git -C "$ws" push -q origin "$c:refs/tags/oma-open-batches/lock/$1"; }
clear_tags() { for r in $(tags); do git -C "$T/origin.git" update-ref -d "$r"; done; }
S=600; now() { date +%s; }

# 1. no list yet: this job takes the lock, lists, publishes
WS=$T/ws1; t0=$(now)
shared_open_batches "$T/o1" 2> "$T/log1" || fail "1: returned 1"
[[ $(calls) == 1 ]] || fail "1: listed $(calls) times, want 1"
cmp -s "$T/o1" "$T/fixture" && cmp -s "$T/o1.paths" "$T/fixture.paths" || fail "1: list differs"
(( OPEN_LIST_AT >= t0 && OPEN_LIST_AT <= $(now) )) || fail "1: OPEN_LIST_AT $OPEN_LIST_AT"
tags | grep -qx "refs/tags/oma-open-batches/list/$OPEN_LIST_AT" || fail "1: no list tag: $(tags | tr '\n' ' ')"
tags | grep -qx "refs/tags/oma-open-batches/lock/$(( t0 / S ))" || tags | grep -qx "refs/tags/oma-open-batches/lock/$(( t0 / S + 1 ))" || fail "1: no lock tag"
grep -q "listed and shared" "$T/log1" || fail "1: log: $(cat "$T/log1")"
first=$OPEN_LIST_AT

# 2. another job, the list fresh: taken, not listed
WS=$T/ws2
shared_open_batches "$T/o2" 2> "$T/log2" || fail "2: returned 1"
[[ $(calls) == 1 ]] || fail "2: listed again"
cmp -s "$T/o2" "$T/fixture" && cmp -s "$T/o2.paths" "$T/fixture.paths" || fail "2: list differs"
[[ $OPEN_LIST_AT == "$first" ]] || fail "2: OPEN_LIST_AT $OPEN_LIST_AT, want $first"
grep -q "the shared list from" "$T/log2" || fail "2: log: $(cat "$T/log2")"
git -C "$T/ws2" for-each-ref 'refs/oma/' | grep -q . && fail "2: a local ref left behind"

# 3. the list stale, this slot's lock another job's: the stale list taken (no listing, no wait)
clear_tags; old=$(( $(now) - 1800 )); put_list "$old"; put_lock "$(( $(now) / S ))"
WS=$T/ws1; BATCH_LIST_SHARE_WAIT=30; export BATCH_LIST_SHARE_WAIT
s0=$(now); shared_open_batches "$T/o3" 2> "$T/log3" || fail "3: returned 1"
[[ $(calls) == 1 ]] || fail "3: listed"
[[ $OPEN_LIST_AT == "$old" ]] || fail "3: OPEN_LIST_AT $OPEN_LIST_AT, want $old"
(( $(now) - s0 < 10 )) || fail "3: waited"
grep -q "another job is listing" "$T/log3" || fail "3: log: $(cat "$T/log3")"

# 4. the lock another job's, the only list too old (over BATCH_LIST_SHARE_MAX): awaited, then listed here
clear_tags; put_list "$(( $(now) - 7000 ))"; put_lock "$(( $(now) / S ))"
BATCH_LIST_SHARE_WAIT=3 shared_open_batches "$T/o4" 2> "$T/log4" || fail "4: returned 1"
[[ $(calls) == 2 ]] || fail "4: listed $(calls), want 2"
grep -q "no shared list came" "$T/log4" || fail "4: log: $(cat "$T/log4")"

# 5. the lock another job's, no list: the new list, published while this job waits, is taken
clear_tags; put_lock "$(( $(now) / S ))"; at5=$(now)
( sleep 2; put_list "$at5" ) &
BATCH_LIST_SHARE_WAIT=20 shared_open_batches "$T/o5" 2> "$T/log5" || fail "5: returned 1"
wait
[[ $(calls) == 2 ]] || fail "5: listed"
[[ $OPEN_LIST_AT == "$at5" ]] || fail "5: OPEN_LIST_AT $OPEN_LIST_AT, want $at5"
grep -q "awaited" "$T/log5" || fail "5: log: $(cat "$T/log5")"

# 6. a fresh list failing its checks (meta count wrong; a bad line): not taken, listed here
clear_tags; at6=$(now); put_list "$at6" "at $at6 count 9"
WS=$T/ws2; shared_open_batches "$T/o6" 2> "$T/log6" || fail "6: returned 1"
[[ $(calls) == 3 ]] || fail "6: listed $(calls), want 3"
grep -q "fails its checks" "$T/log6" || fail "6: log: $(cat "$T/log6")"
cmp -s "$T/o6" "$T/fixture" || fail "6: list differs"
clear_tags; printf '101 alice 2026-12-01T00:00:00Z\nnot a line\n' > "$T/bad"; cp "$T/fixture" "$T/fixture.keep"; cp "$T/bad" "$T/fixture"
at6=$(now); put_list "$at6"; cp "$T/fixture.keep" "$T/fixture"
WS=$T/ws1; shared_open_batches "$T/o6b" 2> "$T/log6b"; [[ $(calls) == 4 ]] || fail "6b: a bad line taken"

# 7. the tags unreadable (origin gone): listed here, as before
mkws "$T/ws4"; git -C "$T/ws4" remote set-url origin "$T/nowhere.git"
WS=$T/ws4; shared_open_batches "$T/o7" 2> "$T/log7" || fail "7: returned 1"
[[ $(calls) == 5 ]] || fail "7: listed $(calls), want 5"
grep -q "could not be read: listed here" "$T/log7" || fail "7: log: $(cat "$T/log7")"

# 8. the lock cannot be written (a hook refuses every tag): listed here
clear_tags; cp -r "$T/origin.git" "$T/ro.git"; printf '#!/bin/sh\nexit 1\n' > "$T/ro.git/hooks/pre-receive"; chmod +x "$T/ro.git/hooks/pre-receive"
mkws "$T/ws5"; git -C "$T/ws5" remote set-url origin "$T/ro.git"
WS=$T/ws5; shared_open_batches "$T/o8" 2> "$T/log8" || fail "8: returned 1"
[[ $(calls) == 6 ]] || fail "8: listed $(calls), want 6"
grep -q "lock could not be written" "$T/log8" || fail "8: log: $(cat "$T/log8")"
grep -q "could not be shared" "$T/log8" || fail "8: log (publish): $(cat "$T/log8")"

# 9. BATCH_LIST_SHARE=0: listed, nothing shared
WS=$T/ws1; BATCH_LIST_SHARE=0 shared_open_batches "$T/o9" 2> /dev/null || fail "9: returned 1"
[[ $(calls) == 7 ]] || fail "9: not listed"; tags | grep -q . && fail "9: tags written"

# 10. the lister deletes tags over BATCH_LIST_SHARE_KEEP old, but the newest list
clear_tags; put_list "$(( $(now) - 20000 ))"; put_list "$(( $(now) - 15000 ))"; put_lock "$(( ($(now) - 20000) / S ))"
WS=$T/ws1; shared_open_batches "$T/o10" 2> "$T/log10" || fail "10: returned 1"
[[ $(calls) == 8 ]] || fail "10: not listed"
left=$(tags | sort | tr '\n' ' ')
[[ $(tags | grep -c /list/) == 1 && $(tags | grep -c /lock/) == 1 ]] || fail "10: tags left: $left"
tags | grep -qx "refs/tags/oma-open-batches/list/$OPEN_LIST_AT" || fail "10: the new list deleted: $left"
# (the newest list is kept even when old: only lists older than it go)
clear_tags; put_list "$(( $(now) - 20000 ))"; _sob_prune 2>/dev/null
[[ $(tags | grep -c /list/) == 1 ]] || fail "10b: the newest list deleted"

# 11. the listing fails: 1, and nothing shared
clear_tags; touch "$T/listfail"
WS=$T/ws1; shared_open_batches "$T/o11" 2> /dev/null && fail "11: returned 0"
tags | grep -q /list/ && fail "11: a list shared"; rm -f "$T/listfail"

if (( FAILS )); then echo "$FAILS failures"; exit 1; fi
echo "ok: shared open-batch list"
