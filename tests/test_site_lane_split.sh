#!/usr/bin/env bash
# The site lane split (tools/site_split.sh; batch-pr.yml's site_claim, site_renew, site_work and site_land jobs) against
# a local origin, the mock site (tests/mock_site.py) and the mock checking server (tests/mock_leanfast.py). Each job runs
# as tools/site_batch.sh with SITE_SPLIT set, in a checkout and work directory of its own (the land job never sees the
# rented runner's objects). The cases:
#   1. a claim end to end: the rules decided by the claim job, the checks by the work job (no call to the site, no push,
#      no token), the landing commit built by the land job from the claim's bytes (its diff exactly the gated files),
#      every receipt reported once; a same-claim proof goes back keeping its place
#   2. the land job run again: nothing reported or landed twice; a receipt the claim no longer holds: not landed or reported
#   3-4. a result without content_sha256, or with a wrong one: nothing lands, back keeping the place
#   5. forged result.json rows: a wrong verdict, other bytes, extra rows and paths, other receipts, wrong batch ids,
#      duplicate rows, a forged deferral (keep, retryAt), a rule's rejection, another claim's result, the server's real
#      verdict for the claim's bytes checked against another commit or unpinned, a replacing or same-claim proof, a
#      rejection against another statement, an accept whose log mentions sorry
#   6. the work job failed or was cancelled: everything back keeping its place (needsLocal kept), and a rerun reports
#      nothing twice
#   7. claim.json changed after the claim job: the work and land jobs stop, nothing sent, landed or reported
#   8. a name the split never lands: back for a hosted runner, and the claim finished by the claim job (no work job)
#   9. the claim job failing after its claim: its files back once, keeping their place
#   10. the renew job: renews while the work job runs, stops once it has ended or the claim holds nothing
#   11. split_diff_ok: the landing commit's diff, checked before the push
#   12. batch-pr.yml: the switch, each job's permissions, runner and secrets, what the land job downloads
# Run: bash tests/test_site_lane_split.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000)); LPORT=$((PORT + 1))
export MOCK_SITE="$fx/site" MOCK_LF="$fx/lf" MOCK_LF_SECRET=00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff
mkdir -p "$MOCK_SITE" "$MOCK_LF"
python3 -I "$here/tests/mock_site.py" "$PORT" & MOCK=$!
python3 -I "$here/tests/mock_leanfast.py" "$LPORT" & MOCKLF=$!
trap 'kill $MOCK $MOCKLF 2>/dev/null; rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc NO_PROXY=127.0.0.1,localhost no_proxy=127.0.0.1,localhost
export BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0 SITE_LIST_RETRY_SECONDS=0 SITE_MAIN_SYNC=0
export LEANFAST_URL="http://127.0.0.1:$LPORT" LEANFAST_KEY_ID=test-key LEANFAST_SECRET=$MOCK_LF_SECRET SITE_REMOTE_WAVES=1
unset OMA_NO_LOCAL_CHECKS SITE_NO_LOCAL_LEAN SITE_SPLIT
for _ in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && curl -s -o /dev/null "$LEANFAST_URL/v1/health" && break; sleep 0.2; done

mkdir -p "$fx/bin"
# gh: an empty search (no open batch); the jobs API answers $fx/jobstate for the job site-work (case 10)
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
[[ -e "$fx/ghfail" ]] && exit 1
if [[ " \$* " == *" search/issues "* ]]; then jq -r "\${!#}" <<< '{"total_count": 0, "incomplete_results": false, "items": []}'; exit \$?; fi
if [[ \$1 == api && \$2 == repos/o/r/actions/runs/77/jobs* ]]; then
  echo "\$*" >> "$fx/gh.jobs"
  jq -r "\${!#}" <<< "{\"jobs\": [{\"name\": \"site-claim\", \"status\": \"completed\"}, {\"name\": \"site-work\", \"status\": \"\$(cat "$fx/jobstate" 2>/dev/null || echo in_progress)\"}]}"; exit \$?
fi
echo "unexpected gh \$*" >&2; exit 1
EOF
chmod +x "$fx/bin/gh"; export PATH="$fx/bin:$PATH"
# no checker here, ever (the split checks only on the checking server): a call fails the case
printf '%s\n' '#!/usr/bin/env bash' "echo \"\$*\" >> '$fx/calls'; exit 1" > "$fx/check.sh"; chmod +x "$fx/check.sh"; export CHECK="$fx/check.sh"

setup() {
  curl -sf -o /dev/null -X POST "$LEANFAST_URL/mock/reset" || fail "the mock checking server did not start a new case"
  rm -rf "$fx/origin.git" "$fx/seed" "$fx/ws-"* "$fx/bc-"* "${MOCK_SITE:?}"/* "${MOCK_LF:?}"/* "$fx/groups" "$fx/calls" "$fx/ghfail" \
    "$fx/claim.json" "$fx/out" "$fx/result.json" "$fx/jobstate" "$fx/gh.jobs" "$fx/evil"*
  git init -q --bare -b main "$fx/origin.git"; git init -q -b main "$fx/seed"
  mkdir -p "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/data"; echo '{}' > "$fx/seed/data/catalog.json"
  echo "s2" > "$fx/seed/statements/s2.lean"; echo "s3" > "$fx/seed/statements/s3.lean"; echo "a long proof of s3" > "$fx/seed/proofs/s3.lean"
  git -C "$fx/seed" add -A && GIT_COMMITTER_DATE="2026-11-01T00:00:00Z" git -C "$fx/seed" commit -qm main
  git -C "$fx/seed" push -q "file://$fx/origin.git" main
  local w; for w in claim work land; do
    git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws-$w" 2>/dev/null; git -C "$fx/ws-$w" checkout -q main
  done
  mkdir -p "$fx/repo/tools"
  cp "$here/tools/site_batch.sh" "$here/tools/site_batch_remote.sh" "$here/tools/site_split.sh" "$here/tools/batch_lib.sh" "$here/tools/leanfast.py" "$fx/repo/tools/"
  echo true > "$MOCK_SITE/live"; : > "$MOCK_SITE/report_releases"
  main0=$(git --git-dir="$fx/origin.git" rev-parse main)
}
ago() { date -u -d "@$(( $(date +%s) - $1 ))" +%Y-%m-%dT%H:%M:%S.%3NZ; }
claim() {   # "<seq>[/<submission>] <path> <handle> <content>" lines -> the mock site's next claim (second-try counts)
  local seq p h c out="" b sub k=0 lines=() l
  mapfile -t lines
  for l in "${lines[@]}"; do read -r seq _ <<< "$l"; sub=s${seq%%/*}; [[ $seq == */* ]] && sub=${seq#*/}; echo "$sub ${seq%%/*}" >> "$fx/groups"; done
  for l in "${lines[@]}"; do
    read -r seq p h c <<< "$l"; k=$(( k + 1 ))
    sub=s${seq%%/*}; [[ $seq == */* ]] && sub=${seq#*/}; seq=${seq%%/*}
    b=$(printf '%s' "$c" | git hash-object --stdin)
    out+=$(jq -nc --argjson q "$seq" --arg p "$p" --arg h "$h" --arg c "$c" --arg b "$b" --arg at "$(ago $(( 3600 - k )))" \
      --arg sub "$sub" --argjson g "$(awk -v s="$sub" '$1 == s { print $2 }' "$fx/groups" | sort -nu | jq -sc '.')" \
      '{seq: $q, path: $p, gitBlob: $b, content: $c, handle: $h, receivedAt: $at, submission: $sub, group: $g, agent: "a", model: "m", claims: [], slow: 0, attempts: 1, runnerFaults: 0}')
    out+=$'\n'
  done
  jq -sc '.' <<< "$out" > "$MOCK_SITE/claim.json"
}
sb() { bash "$fx/repo/tools/site_batch.sh"; }
# the three jobs (each its own checkout and work directory)
run_claim() {
  RC=0; rm -f "$fx/out"
  WS="$fx/ws-claim" BC="$fx/bc-claim" SITE_SPLIT=claim SITE_SPLIT_CLAIM="${CLAIM_AT:-$fx/claim.json}" SITE_SPLIT_OUT="$fx/out" \
    SITE_DEADLINE=$(( $(date +%s) + 8400 )) sb > /dev/null 2> "$fx/err.claim" || RC=$?
  SHA=$(sed -n 's/^sha256=//p' "$fx/out" 2>/dev/null); CL=$(sed -n 's/^claim=//p' "$fx/out" 2>/dev/null)
}
run_work() {
  RC=0
  WS="$fx/ws-work" BC="$fx/bc-work" SITE_SPLIT=work SITE_SPLIT_CLAIM="$fx/claim.json" SITE_SPLIT_SHA256="${1:-$SHA}" \
    SITE_SPLIT_RESULT="$fx/result.json" sb > /dev/null 2> "$fx/err.work" || RC=$?
}
run_land() {
  RC=0
  WS="$fx/ws-land" BC="$fx/bc-land" SITE_SPLIT=land SITE_SPLIT_CLAIM="$fx/claim.json" SITE_SPLIT_SHA256="${1:-$SHA}" \
    SITE_SPLIT_RESULT="$fx/result.json" SITE_SPLIT_WORK="${WORK:-success}" sb > /dev/null 2> "$fx/err.land" || RC=$?
}
reported() { jq -r --argjson s "$1" 'select(.seq == $s) | .outcome + " " + (.sha // .reason // "")' "$MOCK_SITE/reports.log" 2>/dev/null | tail -1; }
nrep() { jq -r --argjson s "$1" 'select(.seq == $s) | .seq' "$MOCK_SITE/reports.log" 2>/dev/null | grep -c . ; }
row() { jq -c --argjson s "$1" '.rows[] | select(.seq == $s)' "$fx/result.json"; }
site_reqs() { grep -c . "$MOCK_SITE/requests.log" 2>/dev/null || echo 0; }
main_now() { git --git-dir="$fx/origin.git" rev-parse main; }
# the landing's diff, "A <mode> <blob> <path>" lines (sorted)
landed_diff() { git --git-dir="$fx/origin.git" diff-tree -r --no-renames --no-abbrev --no-commit-id "$1" "$2" | awk -F'\t' '{ split($1, a, " "); print a[5], a[2], a[4], $2 }' | sort; }
blob_of() { printf '%s' "$1" | git hash-object --stdin; }
forge() { jq -c "$1" "$fx/result.json" > "$fx/result.f" && mv "$fx/result.f" "$fx/result.json"; }
# evil_batch <id> <path> <content> [<commit>]: a batch the rented runner could make with its key (any bytes, any path, any id)
evil_batch() {
  printf '%s' "$3" > "$fx/evil.$1.lean"; printf '%s\t%s\t1\t%s\n' "$1" "$2" "$fx/evil.$1.lean" > "$fx/evil.$1.m"
  python3 -I "$here/tools/leanfast.py" submit "$fx/evil.$1.m" --commit "${4:-$main0}" --client-batch-id "evil-$1-$RANDOM" | jq -r '.body.batch_id'
}

# 1. A claim end to end.
setup
claim <<'EOF'
11 statements/n1.lean alice n1
12 proofs/s2.lean bob p-s2
13/s11 proofs/n1.lean alice p-n1
14 statements/n4.lean carol rejectme
15 statements/s3.lean dave s3
EOF
run_claim
(( RC == 0 )) && [[ $(sed -n 's/^claimed=//p' "$fx/out") == 1 && $(sed -n 's/^work=//p' "$fx/out") == 1 && $CL =~ ^c[0-9]+$ ]] || fail "claim: rc $RC, out $(cat "$fx/out" 2>/dev/null) $(tail -3 "$fx/err.claim")"
[[ $SHA =~ ^[0-9a-f]{64}$ && $(sha256sum < "$fx/claim.json" | cut -c1-64) == "$SHA" ]] || fail "claim: the digest $SHA"
[[ $(sed -n 's/^claimed_at=//p' "$fx/out") =~ ^[0-9]{10}$ ]] || fail "claim: claimed_at"
[[ ! -s $MOCK_LF/posts.log && ! -s $MOCK_SITE/reports.log ]] || fail "claim: sent or reported before the work job"
jq -e '.state[4].verdict == "rejected" and (.state[4].reason | startswith("already on main"))' "$fx/claim.json" > /dev/null || fail "claim: the rule on main already not the claim job's"
before=$(site_reqs)
run_work
(( RC == 0 )) && [[ -s $fx/result.json ]] || fail "work: rc $RC $(tail -5 "$fx/err.work")"
(( $(site_reqs) == before )) || fail "work: the site was called from the rented runner: $(tail -n +$(( before + 1 )) "$MOCK_SITE/requests.log")"
[[ $(main_now) == "$main0" && ! -e $fx/calls ]] || fail "work: pushed, or checked with Lean"
[[ $(row 11 | jq -r .outcome) == landable && $(row 12 | jq -r .outcome) == landable && $(row 13 | jq -r .outcome) == defer &&
   $(row 14 | jq -r .outcome) == rejected && -z $(row 15) ]] || fail "work: result.json $(cat "$fx/result.json")"
[[ $(row 11 | jq -r .batch) =~ ^b_[0-9]+$ ]] || fail "work: no batch for a landable file"
(( $(jq -r 'select(.files[].path == "proofs/n1.lean") | 1' "$MOCK_LF/posts.log" 2>/dev/null | grep -c .) == 0 )) || fail "work: a same-claim proof sent"
gets_before=$(grep -c '"GET", "path": "/v1/batches/b_[0-9]*?' "$MOCK_LF/calls.log")
run_land
(( RC == 0 )) || fail "land: rc $RC $(tail -5 "$fx/err.land")"
m1=$(main_now)
[[ $(git --git-dir="$fx/origin.git" rev-list --parents -n 1 "$m1") == "$m1 $main0" ]] || fail "land: not one commit on main"
[[ $(landed_diff "$main0" "$m1") == "$(printf 'A 100644 %s proofs/s2.lean\nA 100644 %s statements/n1.lean\n' "$(blob_of p-s2)" "$(blob_of n1)" | sort)" ]] ||
  fail "land: the landing's diff: $(landed_diff "$main0" "$m1")"
[[ $(git --git-dir="$fx/origin.git" log -1 --format='%an|%s' "$m1") == "github-actions[bot]|[site] 2 files (claim $CL)" ]] || fail "land: the commit: $(git --git-dir="$fx/origin.git" log -1 --format='%an|%s' "$m1")"
(( $(grep -c '"GET", "path": "/v1/batches/b_[0-9]*?' "$MOCK_LF/calls.log") > gets_before )) || fail "land: no lookup of its own"
[[ $(reported 11) == "landed $m1" && $(reported 12) == "landed $m1" ]] || fail "land: $(reported 11) / $(reported 12)"
[[ $(reported 13) == defer* ]] && ! jq -e 'select(.seq == 13 and .keep)' "$MOCK_SITE/reports.log" > /dev/null || fail "land: the same-claim proof: $(reported 13)"
[[ $(reported 14) == "rejected Lean error: Main.lean:3:1: error: unknown identifier 'foo'" && $(reported 15) == "rejected already on main (a different version)" ]] ||
  fail "land: rejections: $(reported 14) / $(reported 15)"
for s in 11 12 13 14 15; do (( $(nrep "$s") == 1 )) || fail "land: receipt $s reported $(nrep "$s") times"; done
[[ $(jq -r .seq "$MOCK_SITE/credits.log" 2>/dev/null | sort | tr '\n' ' ') == "11 12 " ]] || fail "land: credit $(cat "$MOCK_SITE/credits.log" 2>/dev/null)"

# 2. The land job run again (GitHub's "re-run"): the claim holds nothing: nothing landed or reported twice.
n=$(grep -c . "$MOCK_SITE/reports.log")
run_land
(( RC == 0 )) && [[ $(main_now) == "$m1" ]] && (( $(grep -c . "$MOCK_SITE/reports.log") == n )) && grep -q 'holds nothing any more' "$fx/err.land" ||
  fail "land again: rc $RC, reports $(grep -c . "$MOCK_SITE/reports.log") (were $n) $(tail -2 "$fx/err.land")"

# 2b. A receipt the claim no longer holds when the land job starts (released, or reported by an earlier try): neither
# landed nor reported; the rest as usual.
setup
printf '%s\n' "21 statements/m1.lean alice m1" "22 proofs/s2.lean bob p-s2" | claim
run_claim; run_work
jq -c 'map(select(. != 22))' "$MOCK_SITE/held.json" > "$fx/h" && mv "$fx/h" "$MOCK_SITE/held.json"
run_land
(( RC == 0 )) || fail "2b: rc $RC $(tail -3 "$fx/err.land")"
only_landed 2b statements/m1.lean m1
[[ $(reported 21) == "landed $(main_now)" && $(nrep 22) == 0 ]] || fail "2b: $(reported 21) / $(nrep 22) reports of 22"
[[ $(jq -r .seq "$MOCK_SITE/credits.log" 2>/dev/null | tr '\n' ' ') == "21 " ]] || fail "2b: credit $(cat "$MOCK_SITE/credits.log" 2>/dev/null)"

# 3-4. No content_sha256 (an older gateway), or a wrong one: nothing lands; back, keeping the place.
for mode in nosha badsha; do
  setup; : > "$MOCK_LF/$mode"
  printf '%s\n' "31 statements/n3.lean alice n3" "32 proofs/s2.lean bob p-s2" | claim
  run_claim; run_work; run_land
  (( RC == 0 )) && [[ $(main_now) == "$main0" ]] || fail "$mode: landed, or rc $RC: $(tail -3 "$fx/err.land")"
  for s in 31 32; do
    [[ $(reported "$s") == "defer not decided by the checks on the rented runner: tried again" ]] && ! jq -e "select(.seq == $s and .keep)" "$MOCK_SITE/reports.log" > /dev/null ||
      fail "$mode: $s $(reported "$s")"
  done
done
grep -q 'checked other bytes than the claim' "$fx/err.land" || fail "badsha: not said"

# 5. Forged result.json rows. Each case: a fresh claim of f1 (a new statement) and the proof p-s2, the real work job,
# then its result.json changed as the rented runner could.
forged() {   # $1 a jq filter on result.json (empty: not forged, not landed); $2: content of 51 (default f1)
  setup
  printf '%s\n' "51 statements/f1.lean alice ${2:-f1}" "52 proofs/s2.lean bob p-s2" | claim
  run_claim; run_work; B51=$(row 51 | jq -r '.batch // ""')
  [[ -n $1 ]] || return 0   # (no filter: the caller forges, then lands)
  forge "$1"; run_land
}
nothing_landed() { [[ $(main_now) == "$main0" ]] || fail "$1: landed $(landed_diff "$main0" "$(main_now)")"; }
only_landed() {   # $1 case, then "<path> <content>" pairs: exactly those landed, in one commit on main0
  local c=$1 m want=""; shift; m=$(main_now)
  while (( $# )); do want+="A 100644 $(blob_of "$2") $1"$'\n'; shift 2; done
  [[ $(git --git-dir="$fx/origin.git" rev-parse "$m^") == "$main0" && $(landed_diff "$main0" "$m") == "$(sort <<< "${want%$'\n'}")" ]] || fail "$c: landed $(landed_diff "$main0" "$m")"
}
# 5a. a wrong verdict: the server rejected 51 (rejectme), the runner says landable; it accepted 52, the runner says
# rejected: the server's verdict, looked up, decides both
forged '.rows |= map(if .seq == 51 then .outcome = "landable" elif .seq == 52 then .outcome = "rejected" | .reason = "forged" else . end)' rejectme
[[ $(reported 51) == "rejected Lean error: Main.lean:3:1: error: unknown identifier 'foo'" && $(reported 52) == landed* ]] || fail "5a: $(reported 51) / $(reported 52)"
only_landed 5a proofs/s2.lean p-s2
# 5b. other bytes: the runner sends its own bytes under 51's id and path, and names that batch
forged ""
EVB=$(evil_batch s51 statements/f1.lean "evil")
[[ $EVB =~ ^b_[0-9]+$ ]] || fail "5b: no evil batch ($EVB)"
forge ".rows |= map(if .seq == 51 then .batch = \"$EVB\" else . end)"; run_land
[[ $(reported 51) == defer* ]] && grep -q 'checked other bytes than the claim' "$fx/err.land" || fail "5b: $(reported 51)"
only_landed 5b proofs/s2.lean p-s2
! git --git-dir="$fx/origin.git" cat-file -e "$(blob_of evil)" 2>/dev/null || fail "5b: the runner's bytes reached origin"
# 5c. extra rows and paths: a receipt not in the claim, a workflow path, objects named: only the claim's files land
forged ".rows += [{seq: 999, outcome: \"landable\", batch: \"$B51\", path: \".github/workflows/x.yml\"}] | .commit = \"$main0\" | .bundle = \"x\" | .rows |= map(. + {path: \".github/workflows/x.yml\", content: \"evil\"})"
only_landed 5c proofs/s2.lean p-s2 statements/f1.lean f1
[[ -z $(reported 999) ]] || fail "5c: a receipt not in the claim reported"
# 5d. other receipts: 51 named with a batch that holds only another receipt's job; 52 with a batch whose s52 job has
# 52's very bytes, at another path (a proof checked against another statement)
forged ""
EVB1=$(evil_batch s52 proofs/s2.lean p-s2); EVB2=$(evil_batch s52 proofs/s3.lean p-s2)
forge ".rows |= map(if .seq == 51 then .batch = \"$EVB1\" elif .seq == 52 then .batch = \"$EVB2\" else . end)"; run_land
nothing_landed 5d; [[ $(reported 51) == defer* && $(reported 52) == defer* ]] || fail "5d: $(reported 51) / $(reported 52)"
# 5e. wrong batch ids: one the server does not know, one that is not an id
forged '.rows |= map(if .seq == 51 then .batch = "b_999" elif .seq == 52 then .batch = "../v1/capacity" else . end)'
nothing_landed 5e; [[ $(reported 51) == defer* && $(reported 52) == defer* ]] || fail "5e: $(reported 51) / $(reported 52)"
# 5f. two rows for one receipt: no answer for it
forged '.rows += [.rows[] | select(.seq == 51)]'
only_landed 5f proofs/s2.lean p-s2; [[ $(reported 51) == "defer not decided by the checks on the rented runner: tried again" ]] || fail "5f: $(reported 51)"
# 5g. a forged deferral (a keep, a retry far away, a reason not printable) and a rule's rejection with no batch: a bounded
# deferral, never a keep; never a rejection
forged '.rows = [{seq: 51, outcome: "defer", reason: "forged\u0007 é", retryAt: "2099-01-01T00:00:00Z", keep: "count", slow: true, runnerFault: "yes"}, {seq: 52, outcome: "rejected", reason: "already on main", batch: ""}]'
nothing_landed 5g
jq -e 'select(.seq == 51) | (.outcome == "defer") and (.keep == null) and (.slow == true) and (.runnerFault == null) and (.reason == "rented runner: forged ")' "$MOCK_SITE/reports.log" > /dev/null || fail "5g: $(jq -c 'select(.seq == 51)' "$MOCK_SITE/reports.log")"
r=$(jq -r 'select(.seq == 51) | .retryAt' "$MOCK_SITE/reports.log"); r=$(date -u -d "$r" +%s)
(( r <= $(date +%s) + 7 * 86400 + 5 )) || fail "5g: retryAt not bounded ($r)"
[[ $(reported 52) == "defer not decided by the checks on the rented runner: tried again" ]] || fail "5g: a rule's rejection from the runner: $(reported 52)"
# 5h. another claim's result.json: not read
forged '.claim = "c20260101000000123"'
nothing_landed 5h; grep -q "not this claim's" "$fx/err.land" && [[ $(reported 51) == defer* && $(reported 52) == defer* ]] || fail "5h: $(reported 51)"

# 5i. the claim's very bytes, at its path, under its id, but checked against a commit not on main (env_commit), or
# without env_pinned: not landed (back keeping its place; for a hosted runner)
forged ""
EVB=$(evil_batch s51 statements/f1.lean f1 "$(printf 'e%.0s' $(seq 40))")
forge ".rows |= map(if .seq == 51 then .batch = \"$EVB\" else . end)"; run_land
only_landed 5i proofs/s2.lean p-s2
[[ $(reported 51) == defer* ]] && grep -q "env_commit (eeee.*) is not a commit of main" "$fx/err.land" || fail "5i: $(reported 51)"
forged ""
: > "$MOCK_LF/unpinned"; EVB=$(evil_batch s51 statements/f1.lean f1); rm -f "$MOCK_LF/unpinned"
forge ".rows |= map(if .seq == 51 then .batch = \"$EVB\" else . end)"; run_land
only_landed 5j proofs/s2.lean p-s2
jq -e 'select(.seq == 51 and .outcome == "defer" and .needsLocal == true)' "$MOCK_SITE/reports.log" > /dev/null || fail "5j: $(reported 51)"

# 5k. a file the rented runner's checks gave back, named landable with the server's real accept: a proof that replaces
# one on main (the server's accept lands only a new file), and a proof whose statement is in the same claim (checked
# against main, where that statement is not yet): neither lands; the first for a hosted runner, the second back keeping
# its place
setup
printf '%s\n' "51 statements/f1.lean alice f1" "52 proofs/s2.lean bob p-s2" "54 proofs/s3.lean carol p-s3" "55/s51 proofs/f1.lean alice p-f1" | claim
run_claim; run_work; B51=$(row 51 | jq -r '.batch // ""')
[[ $(row 54 | jq -r .outcome) == defer && $(row 55 | jq -r .outcome) == defer ]] || fail "5k: the work job's own result: $(cat "$fx/result.json")"
EVB=$(evil_batch s55 proofs/f1.lean p-f1)
forge ".rows |= map(if .seq == 54 then {seq: 54, outcome: \"landable\", batch: \"$B51\"} elif .seq == 55 then {seq: 55, outcome: \"landable\", batch: \"$EVB\"} else . end)"
run_land
(( RC == 0 )) || fail "5k: rc $RC $(tail -3 "$fx/err.land")"
only_landed 5k proofs/s2.lean p-s2 statements/f1.lean f1
jq -e 'select(.seq == 54 and .outcome == "defer" and .needsLocal == true)' "$MOCK_SITE/reports.log" > /dev/null || fail "5k: 54 $(reported 54)"
[[ $(reported 55) == "defer its prerequisite is a file of this claim, not on main yet: checked in a later claim" ]] || fail "5k: 55 $(reported 55)"
# 5l. a rejection the server made against a statement other than the one this claim meant (main moved after the claim:
# the runner names a batch checked at the new main): not reported as a rejection, back keeping its place
setup
printf '%s\n' "51 statements/f1.lean alice f1" "52 proofs/s2.lean bob p-s2 rejectme" | claim
run_claim; run_work
[[ $(row 52 | jq -r .outcome) == rejected ]] || fail "5l: the work job's own result: $(cat "$fx/result.json")"
echo "s2, restated" > "$fx/seed/statements/s2.lean"; git -C "$fx/seed" commit -qam "s2 restated"; git -C "$fx/seed" push -q "file://$fx/origin.git" main
EVB=$(evil_batch s52 proofs/s2.lean "p-s2 rejectme" "$(main_now)")
forge ".rows |= map(if .seq == 52 then .batch = \"$EVB\" else . end)"; run_land
[[ $(reported 52) == defer* ]] && grep -q 'rejected against prerequisites (or its own path) this claim did not mean' "$fx/err.land" || fail "5l: $(reported 52)"
[[ $(reported 51) == landed* ]] || fail "5l: 51 $(reported 51)"

# 5m. the server's real accept of a proof whose log mentions sorry, named landable: not landed, for a hosted runner
setup
printf '%s\n' "51 statements/f1.lean alice f1" "52 proofs/s2.lean bob p-s2 sorrywarn" | claim
run_claim; run_work; B51=$(row 51 | jq -r '.batch // ""')
[[ $(row 52 | jq -r .outcome) == defer ]] || fail "5m: the work job's own result: $(cat "$fx/result.json")"
forge ".rows |= map(if .seq == 52 then {seq: 52, outcome: \"landable\", batch: \"$B51\"} else . end)"; run_land
only_landed 5m statements/f1.lean f1
jq -e 'select(.seq == 52 and .outcome == "defer" and .needsLocal == true)' "$MOCK_SITE/reports.log" > /dev/null || fail "5m: $(reported 52)"

# 6. The work job failed or was cancelled: every file back, keeping its place (its stored needsLocal kept), whatever
# result.json says; then a rerun reports nothing twice.
for w in failure cancelled; do
  setup
  printf '%s\n' "61 statements/g1.lean alice g1" "62 proofs/s2.lean bob p-s2" | claim
  jq 'map(if .seq == 62 then . + {needsLocal: true} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
  run_claim; run_work
  [[ $(row 61 | jq -r .outcome) == landable ]] || fail "6 $w: the work job's own result: $(cat "$fx/result.json")"
  WORK=$w run_land
  (( RC == 0 )) || fail "6 $w: rc $RC $(tail -3 "$fx/err.land")"
  nothing_landed "6 $w"
  [[ $(reported 61) == defer* ]] && jq -e 'select(.seq == 62 and .outcome == "defer" and .needsLocal == true and .keep == null)' "$MOCK_SITE/reports.log" > /dev/null &&
    ! jq -e 'select(.seq == 61 and (.keep or .needsLocal))' "$MOCK_SITE/reports.log" > /dev/null || fail "6 $w: $(cat "$MOCK_SITE/reports.log")"
  n=$(grep -c . "$MOCK_SITE/reports.log"); WORK=success run_land
  (( $(grep -c . "$MOCK_SITE/reports.log") == n )) && nothing_landed "6 $w, again" || fail "6 $w: reported twice"
done

# 7. claim.json changed after the claim job (an artifact the rented runner replaced): the work and land jobs stop.
setup
printf '%s\n' "71 statements/h1.lean alice h1" | claim
run_claim
jq -c '.answer.files[0].content = "evil" | .answer.files[0].gitBlob = "'"$(blob_of evil)"'"' "$fx/claim.json" > "$fx/cj" && mv "$fx/cj" "$fx/claim.json"
run_work; (( RC != 0 )) && [[ ! -e $fx/result.json && ! -s $MOCK_LF/posts.log ]] || fail "7: the work job went on: rc $RC"
printf '{"v": 1, "claim": "%s", "rows": []}\n' "$CL" > "$fx/result.json"
run_land; (( RC != 0 )) && [[ $(main_now) == "$main0" && ! -s $MOCK_SITE/reports.log ]] || fail "7: the land job went on: rc $RC"
grep -q "claim.json is not the claim job's" "$fx/err.land" || fail "7: not said"
run_land "$(printf '%064d' 0)"; (( RC != 0 )) && [[ ! -s $MOCK_SITE/reports.log ]] || fail "7: another digest accepted"

# 8. A name the split never lands (a quote): back for a hosted runner at once (needsLocal); with nothing left for the
# checking server, the claim job finishes the claim itself (no claim.json, no work job).
setup
printf '%s\n' "81 statements/o'k.lean alice ok" | claim
run_claim
(( RC == 0 || RC == 6 )) && [[ $(sed -n 's/^claimed=//p' "$fx/out") == 1 && $(sed -n 's/^work=//p' "$fx/out") == 0 && ! -e $fx/claim.json ]] ||
  fail "8: rc $RC, out $(cat "$fx/out" 2>/dev/null)"
jq -e 'select(.seq == 81 and .outcome == "defer" and .needsLocal == true and (.reason | startswith("needs hosted runner")))' "$MOCK_SITE/reports.log" > /dev/null || fail "8: $(reported 81)"

# 9. The claim job failing after its claim: the files back once, keeping their place. (a) claim.json cannot be written;
# (b) the open batches cannot be read (the claim's own report, then exit 4: not reported again)
setup
printf '%s\n' "91 statements/k1.lean alice k1" "92 proofs/s2.lean bob p-s2" | claim
CLAIM_AT="$fx/no/such/dir/claim.json" run_claim
(( RC != 0 )) && [[ $(reported 91) == "defer the claim's job stopped before its checks: tried again" && $(nrep 91) == 1 && $(nrep 92) == 1 ]] || fail "9a: rc $RC $(cat "$MOCK_SITE/reports.log" 2>/dev/null)"
[[ ! -s $fx/out ]] || fail "9a: outputs written: $(cat "$fx/out")"
setup; : > "$fx/ghfail"
printf '%s\n' "93 statements/k3.lean alice k3" | claim
run_claim
(( RC == 4 )) && (( $(nrep 93) == 1 )) || fail "9b: rc $RC, reported $(nrep 93) times"

# 10. The renew job: renews at once, then stops once the work job has ended (the jobs API) or the claim holds nothing.
setup
printf '%s\n' "101 statements/r1.lean alice r1" | claim
run_claim
renew() { WS="$fx/ws-claim" BC="$fx/bc-renew" SITE_SPLIT=renew SITE_SPLIT_CLAIM="$fx/claim.json" SITE_SPLIT_SHA256="${RSHA:-$SHA}" SITE_SPLIT_RUN_ID=77 \
  SITE_SPLIT_WORK_JOB=site-work SITE_SPLIT_POLL_SECONDS=1 SITE_RENEW_SECONDS=60 SITE_SPLIT_RENEW_UNTIL=$(( $(date +%s) + ${1:-60} )) sb 2> "$fx/err.renew"; }
renew & rp=$!
sleep 3; echo completed > "$fx/jobstate"
for _ in $(seq 1 20); do kill -0 "$rp" 2>/dev/null || break; sleep 0.5; done
if kill -0 "$rp" 2>/dev/null; then kill "$rp"; fail "10: the renew job did not stop after the work job ended"; fi
wait "$rp"; (( $? == 0 )) || fail "10: rc $(tail -2 "$fx/err.renew")"
(( $(jq -r 'select(.action == "renew") | 1' "$MOCK_SITE/requests.log" | grep -c .) >= 1 )) && grep -q 'the work job has ended' "$fx/err.renew" || fail "10: $(cat "$fx/err.renew")"
bounded() {   # bounded <command...>: its status, or 124 once it ran 20 s (then stopped)
  "$@" & local p=$! k; for (( k = 0; k < 40; k++ )); do kill -0 "$p" 2>/dev/null || break; sleep 0.5; done
  kill -0 "$p" 2>/dev/null && { kill "$p"; wait "$p"; return 124; }; wait "$p"
}
rm -f "$fx/jobstate"; : > "$MOCK_SITE/lapsed"
bounded renew && grep -q 'holds nothing any more' "$fx/err.renew" || fail "10: lapsed: $(tail -2 "$fx/err.renew")"
rm -f "$MOCK_SITE/lapsed"
bounded renew 2 && grep -q 'the time bound is reached' "$fx/err.renew" || fail "10: time bound: $(tail -2 "$fx/err.renew")"
RSHA=$(printf '%064d' 0) bounded renew && fail "10: another digest accepted"
grep -q "claim.json is not the claim job's" "$fx/err.renew" || fail "10: another digest: $(tail -2 "$fx/err.renew")"

# 11. split_diff_ok, the check of the landing commit's diff before its push.
setup
G=(git -C "$fx/ws-land")
mk() {   # mk <parents...> -- <path> <content> [<mode>]...: a commit on main0's tree with these files added
  local idx="$fx/idx" ps=() t; rm -f "$idx"; GIT_INDEX_FILE=$idx "${G[@]}" read-tree "$main0"
  while [[ $1 != -- ]]; do ps+=(-p "$1"); shift; done; shift
  while (( $# )); do GIT_INDEX_FILE=$idx "${G[@]}" update-index --add --cacheinfo "${3:-100644},$(printf '%s' "$2" | "${G[@]}" hash-object -w --stdin),$1"; shift 3; done
  t=$(GIT_INDEX_FILE=$idx "${G[@]}" write-tree); "${G[@]}" commit-tree "$t" "${ps[@]}" -m x
}
# shellcheck disable=SC2034,SC2329  # (the globals tools/site_split.sh reads; log and die are its)
dok() {   # dok <commit> <index>... : split_diff_ok in a shell of its own, on files 0 (statements/d0.lean) and 1 (proofs/s2.lean)
  ( G=("${G[@]}"); BC="$fx/bc-land"; mkdir -p "$BC"; log() { :; }; die() { exit 9; }
    # shellcheck source=/dev/null
    source "$here/tools/site_split.sh"
    PATHS=(statements/d0.lean proofs/s2.lean "statements/o'k.lean"); BLOB=("$(blob_of d0)" "$(blob_of p2)" "$(blob_of ok)"); SEQ=(1 2 3)
    VERDICT=(accepted accepted accepted); SPLIT_OK=([0]=1 [1]=1 [2]=1); [[ -z ${NOOK:-} ]] || unset "SPLIT_OK[$NOOK]"
    split_diff_ok "$main0" "$@" )
}
good=$(mk "$main0" -- statements/d0.lean d0 100644 proofs/s2.lean p2 100644)
dok "$good" 0 1 || fail "11: the right commit refused"
NOOK=1 dok "$good" 0 1 && fail "11: a file not gated let through"
dok "$(mk "$main0" -- statements/d0.lean d0 100644 proofs/s2.lean p2 100644 .github/workflows/x.yml evil 100644)" 0 1 && fail "11: an extra path let through"
dok "$(mk "$main0" -- statements/d0.lean d0 100644 proofs/s2.lean p2 100644 tools/check.sh evil 100755)" 0 1 && fail "11: an extra tool let through"
dok "$(mk "$main0" -- statements/d0.lean d0 100644 proofs/s2.lean evil 100644)" 0 1 && fail "11: other bytes let through"
dok "$(mk "$main0" -- statements/d0.lean d0 100755 proofs/s2.lean p2 100644)" 0 1 && fail "11: an executable let through"
dok "$(mk "$main0" -- statements/d0.lean d0 100644)" 0 1 && fail "11: a missing file let through"
dok "$(mk "$main0" -- statements/s2.lean d0 100644 proofs/s2.lean p2 100644)" 0 1 && fail "11: a modified file let through"
other=$("${G[@]}" commit-tree "$main0^{tree}" -p "$main0" -m other)
dok "$(mk "$main0" "$other" -- statements/d0.lean d0 100644 proofs/s2.lean p2 100644)" 0 1 && fail "11: two parents let through"
dok "$(mk "$other" -- statements/d0.lean d0 100644 proofs/s2.lean p2 100644)" 0 1 && fail "11: another parent let through"
dok "$(mk "$main0" -- "statements/o'k.lean" ok 100644)" 2 && fail "11: a name outside LAND_RE let through"
dok "$good" && fail "11: no file let through"
# (and the land job runs it on the commit it pushes, after commit-tree, before the push)
awk '/^land_accepted\(\)/ { f = 1 } f && /commit-tree/ { c = 1 } f && c && /\[\[ \$SPLIT != land \]\] \|\| split_diff_ok "\$LIVE" "\$C" "\$\{LANDED\[@\]\}" \|\| die/ { d = 1 } f && /push -q origin "\$C:refs\/heads\/main"/ { p = 1; if (!d) bad = 1 } END { exit !(d && p && !bad) }' \
  "$here/tools/site_batch.sh" || fail "11: the land job does not check the landing commit before its push"

# 12. batch-pr.yml: the switch, each job's permissions, runner and secrets, what the land job reads.
python3 -I - "$here/.github/workflows/batch-pr.yml" "$here/.github/workflows/test.yml" <<'PY' || fail "12: batch-pr.yml"
import json, re, sys, yaml
w = yaml.safe_load(open(sys.argv[1])); J = w["jobs"]
def ev(expr, inputs, vars, needs=None):
    e = expr.strip(); assert e.startswith("${{") and e.endswith("}}"), e
    py = e[3:-2].strip().replace("&&", " and ").replace("||", " or ").replace("!(", " not (")
    names = set(re.findall(r"[A-Za-z_][A-Za-z_.]*", re.sub(r"'[^']*'", "", py)))
    assert names <= {"and", "or", "not", "inputs.lane", "vars.RENTED_RUNNER_LABEL", "vars.SITE_LANE_SPLIT", "fromJSON", "format", "toJSON"}, names
    py = py.replace("inputs.lane", "I").replace("vars.RENTED_RUNNER_LABEL", "V").replace("vars.SITE_LANE_SPLIT", "S")
    fmt = lambda f, *a: re.sub(r"\{(\d+)\}", lambda m: str(a[int(m.group(1))]), f)
    return eval(py, {"I": inputs.get("lane", ""), "V": vars.get("RENTED_RUNNER_LABEL", ""), "S": vars.get("SITE_LANE_SPLIT", ""),
                     "fromJSON": json.loads, "toJSON": json.dumps, "format": fmt})
on = {"SITE_LANE_SPLIT": "1", "RENTED_RUNNER_LABEL": "lts-rented"}
# the switch: the split only for a lane's run with both variables; else the batch job, as before
for inp, var, split in (({"lane": "site-0"}, on, True), ({}, on, False), ({"lane": "site-1"}, {"RENTED_RUNNER_LABEL": "x"}, False),
                        ({"lane": "site-0"}, {"SITE_LANE_SPLIT": "1"}, False), ({"lane": "site-0"}, {"SITE_LANE_SPLIT": "true", "RENTED_RUNNER_LABEL": "x"}, False),
                        ({"lane": "site-0"}, {}, False)):
    assert bool(ev(J["batch"]["if"], inp, var)) is (not split) and bool(ev(J["site_claim"]["if"], inp, var)) is split, (inp, var)
assert set(J) == {"batch", "site_claim", "site_renew", "site_work", "site_land"}, set(J)
# runners: only the work job on the rented label; every other split job GitHub-hosted
assert ev(J["site_work"]["runs-on"], {}, on) == ["self-hosted", "lts-rented"], J["site_work"]["runs-on"]
for j in ("site_claim", "site_renew", "site_land"):
    assert J[j]["runs-on"] == "ubuntu-latest", j
# the work job: no permission at all, no token, no secret but the checking server's key, nothing written to GitHub but
# its result artifact; its first step the rented runner's guard (the batch job's)
wk = J["site_work"]; t = json.dumps(wk)
assert wk["permissions"] == {} and wk["name"] == "site-work" and wk["needs"] == "site_claim", wk.get("permissions")
assert wk["if"] == "${{ needs.site_claim.outputs.work == '1' }}", wk["if"]
assert set(re.findall(r"secrets\.([A-Za-z0-9_]+)", t)) == {"LEANFAST_KEY_ID", "LEANFAST_SECRET"}, re.findall(r"secrets\.\w+", t)
for bad in ("token", "id-token", "GH_TOKEN", "ACTIONS_ID_TOKEN", "WRITER", "DATABASE", "MERGER", "PRIVATE_KEY", "APP_ID", "APP_KEY", "persist-credentials", "actions/checkout", "git push", "SITE_OIDC"):
    assert bad.lower() not in t.lower(), bad
assert wk["steps"][0] == next(s for s in J["batch"]["steps"] if s.get("name") == "Rented runner, this repository's main only"), wk["steps"][0]
uses = [s["uses"] for s in wk["steps"] if "uses" in s]
assert uses == ["actions/download-artifact@v4", "actions/upload-artifact@v4"], uses
up = [s for s in wk["steps"] if s.get("uses") == "actions/upload-artifact@v4"][0]["with"]
assert up["name"] == "site-result" and up["path"].endswith("/split/result.json"), up
run = [s for s in wk["steps"] if s.get("name") == "The claim's checks on the checking server"][0]
assert run["env"]["SHA"] == "${{ needs.site_claim.outputs.sha256 }}" and "SITE_SPLIT=work" in run["run"], run
# the claim job: hosted, the claim and its digest as outputs
cl = J["site_claim"]
assert cl["permissions"] == {"contents": "read", "pull-requests": "read", "id-token": "write"}, cl["permissions"]
assert cl["outputs"]["sha256"] == "${{ steps.claim.outputs.sha256 }}" and cl["outputs"]["work"] == "${{ steps.claim.outputs.work }}"
assert "SITE_SPLIT=claim" in [s for s in cl["steps"] if s.get("id") == "claim"][0]["run"]
# the renew job
rn = J["site_renew"]
assert rn["permissions"] == {"contents": "read", "actions": "read", "id-token": "write"}, rn["permissions"]
assert "SITE_SPLIT_WORK_JOB=site-work" in json.dumps(rn) and rn["if"] == wk["if"]
# the land job: after the claim job succeeded, whatever the work job did (cancelled too); downloads the claim and, only
# after the work job succeeded, the result; never anything else of the rented runner's (no bundle, no fetch of it)
ld = J["site_land"]; lt = json.dumps(ld)
assert ld["needs"] == ["site_claim", "site_work"] and ld["permissions"] == {"contents": "write", "id-token": "write", "actions": "write"}, ld
assert ld["if"] == "${{ always() && needs.site_claim.result == 'success' && needs.site_claim.outputs.claimed == '1' }}", ld["if"]
dl = [s for s in ld["steps"] if s.get("uses") == "actions/download-artifact@v4"]
assert [s["with"]["name"] for s in dl] == ["site-claim", "site-result"], dl
assert "needs.site_work.result == 'success'" in dl[1]["if"], dl[1]
assert "bundle" not in lt and not re.search(r"fetch(?!-depth)", lt) and "result/result.json" in lt
step = [s for s in ld["steps"] if s.get("name") == "Land, report and credit"][0]
assert step["env"]["SHA"] == "${{ needs.site_claim.outputs.sha256 }}" and step["env"]["WORK"] == "${{ needs.site_work.result }}", step["env"]
assert "upload-artifact" not in lt
# CI runs this script
assert "bash tests/test_site_lane_split.sh" in open(sys.argv[2]).read()
PY

(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "site lane split: all checks passed"
