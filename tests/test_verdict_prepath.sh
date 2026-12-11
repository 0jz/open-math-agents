#!/usr/bin/env bash
# The pre-path deadline of tools/verdict_one.sh: a review that publishes no filing-order path within
# MERGER_PREPATH_DEADLINE seconds gives its turn up (exit 75) and leaves no read behind; a quick review is untouched;
# the merger's own `timeout` still ends a worker with TERM; and main_graph never lazy-fetches.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'pkill -f "gh-hang:$T/" 2>/dev/null || :; rm -rf "$T"' EXIT
fail() { echo "FAIL: $*"; exit 1; }
mkdir -p "$T/bin"
cat > "$T/bin/gh" <<'GH'
#!/usr/bin/env bash
case ${GH_STUB:-hang} in
  hang) exec bash -c 'sleep 300; :' "gh-hang:$PWD" ;;   # a read that never answers, marked by its work dir
  closed) printf '{"state":"closed","base":{"ref":"main"},"head":{"sha":"%s"}}\n' "$HEAD_SHA" ;;
esac
GH
chmod +x "$T/bin/gh"
setup() {  # $1 case name: a work dir with base/ (main's tools) and artifact/
  W=$T/$1; mkdir -p "$W/artifact" "$W/base"; ln -s "$ROOT/tools" "$W/base/tools"
  echo 12345 > "$W/artifact/pr.txt"; echo '{"verdict":"accepted"}' > "$W/artifact/verdict.json"
}
run() {  # $1 work dir, rest: env; prints the exit code
  local w=$1; shift
  ( cd "$w" && env PATH="$T/bin:$PATH" REPO=o/r RUN_URL=u RUN_ID=1 RUN_ATTEMPT=1 HEAD_SHA=$(printf 'a%.0s' {1..40}) \
      MERGER_V2=1 MERGER_V3=1 OMA_ORDER_MODE=use OMA_ORDER_TICKET="$w/ticket" GH_GET_PAUSE=0 "$@" bash "$ROOT/tools/verdict_one.sh" ) \
    > "$w/log.txt" 2>&1 && echo 0 || echo $?
}
alive() { pgrep -f "gh-hang:$T/$1" >/dev/null; }

# 1. A read that hangs: the turn is given up after the deadline, exit 75, nothing left running.
setup hang; t0=$SECONDS
rc=$(run "$T/hang" MERGER_PREPATH_DEADLINE=3 timeout 60 bash -c 'exec "$@"' _)
(( rc == 75 )) || { cat "$T/hang/log.txt"; fail "hung read: exit $rc, want 75"; }
(( SECONDS - t0 <= 12 )) || fail "hung read took $(( SECONDS - t0 ))s"
grep -q 'filing order: no path published within 3s, gave up the turn' "$T/hang/log.txt" || fail "no give-up line"
grep -q 'prepathstop=' "$T/hang/log.txt" || fail "no prepathstop tick"
sleep 1; ! alive hang || fail "a read of the hung review is still running"
echo "ok 1 hung read gives the turn up"

# 2. Path already published (an early rejection release): no watchdog, the slow read is the worker timeout's.
setup published; : > "$T/published/ticket.path"
rc=$(run "$T/published" MERGER_PREPATH_DEADLINE=2 timeout 6 bash -c 'exec "$@"' _)
(( rc == 124 )) || fail "published path: exit $rc, want 124 (the outer timeout)"
echo "ok 2 no deadline once the path is published"

# 3. Order off (observe/off mode) or deadline 0: no watchdog.
setup off
rc=$(run "$T/off" MERGER_PREPATH_DEADLINE=0 timeout 6 bash -c 'exec "$@"' _)
(( rc == 124 )) || fail "deadline 0: exit $rc, want 124"
setup observe
rc=$(run "$T/observe" OMA_ORDER_MODE=observe MERGER_PREPATH_DEADLINE=2 timeout 6 bash -c 'exec "$@"' _)
(( rc == 124 )) || fail "observe: exit $rc, want 124"
echo "ok 3 off when the deadline is 0 or the order is not used"

# 4. A quick review ends normally and leaves no watchdog behind.
setup quick
rc=$(run "$T/quick" GH_STUB=closed MERGER_PREPATH_DEADLINE=30)
(( rc == 0 )) || { cat "$T/quick/log.txt"; fail "quick review: exit $rc"; }
sleep 2; ! pgrep -f "^bash $ROOT/tools/verdict_one.sh" >/dev/null || fail "a watchdog or worker is left running"
echo "ok 4 quick review untouched"

# 5. The merger's own timeout (TERM, no -k) still ends a worker inside the window.
setup term; t0=$SECONDS
rc=$(run "$T/term" MERGER_PREPATH_DEADLINE=100 timeout 3 bash -c 'exec "$@"' _)
(( rc == 124 )) || fail "outer timeout: exit $rc, want 124"
(( SECONDS - t0 <= 8 )) || fail "outer timeout took $(( SECONDS - t0 ))s"
echo "ok 5 TERM still ends the worker"

# 6. main_graph and the head reader never lazy-fetch (only the bounded fetch may reach GitHub).
grep -n 'cat-file -e "\$1^{commit}"' "$ROOT/tools/verdict_one.sh" | grep -v -- '--no-lazy-fetch' && fail "lazy cat-file in main_graph"
grep -q 'GIT_NO_LAZY_FETCH=1 python3 -I base/tools/batch_heads.py files' "$ROOT/tools/verdict_one.sh" || fail "batch_heads.py files may lazy-fetch"
echo "ok 6 no lazy fetch before the path"
echo "all passed"
