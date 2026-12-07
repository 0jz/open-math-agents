#!/usr/bin/env bash
# The site lane split (tools/site_split.sh; batch-pr.yml's site_claim, site_renew, site_work and site_land jobs) against
# a local origin, the mock site (tests/mock_site.py) and the mock checking server (tests/mock_leanfast.py). Each job runs
# as tools/site_batch.sh with SITE_SPLIT set, in a checkout and work directory of its own (the land job never sees the
# rented runner's objects). The cases:
#   1. a claim end to end: the rules decided by the claim job, the checks by the work job (no call to the site, no push,
#      no token, its own key; result.json batch ids only), every outcome decided by the land job from the server's
#      results it reads with its own key (the read grant), the landing commit built by it from the claim's bytes (its
#      diff exactly the gated files), every receipt reported once; a same-claim proof goes back keeping its place
#   2. the land job run again: nothing reported or landed twice; a receipt the claim no longer holds: not landed or reported
#   3-4. content_sha256 missing, wrong, or the job's and its result's not the same: nothing lands, back keeping the
#      place; either one alone, right: lands
#   5. forged result.json: fake verdicts and other fields beside the batch ids, other bytes, other receipts' batches,
#      wrong batch ids, over 256 KiB, another schema, another claim's; the server's real verdict for the claim's bytes
#      checked against another commit or unpinned, a replacing or same-claim proof, a rejection against another
#      statement, an accept whose log mentions sorry: each decided by the land job's rules alone
#   5n. no read grant: the land job cannot read the rented key's batches: everything back keeping its place
#   5o. the server's deferrals mapped by the land job (slow, runnerFault, slowPassed, the server's doing, needs hosted)
#   5p. the work job's batches: 40 files at most, sized by its key's room; a 429 waited out
#   6. the work job failed or was cancelled: everything back keeping its place (needsLocal kept), and a rerun reports
#      nothing twice
#   7. claim.json changed after the claim job: the work and land jobs stop, nothing sent, landed or reported
#   8. a name the split never lands: back for a hosted runner, and the claim finished by the claim job (no work job)
#   9. the claim job failing after its claim: its files back once, keeping their place
#   10. the renew job: renews while the work job runs, stops once it has ended or the claim holds nothing
#   11. split_diff_ok: the landing commit's diff, checked before the push
#   12. batch-pr.yml: the switch, each job's permissions, runner and secrets (the work job its own key only), what the
#       land job downloads, and that it runs nothing of it (main's tools, checked out by it)
#   12b. the land job's tools: the downloads only ever jq's, stat's or sha256sum's input; nothing evaluated or sourced
# Run: bash tests/test_site_lane_split.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000)); LPORT=$((PORT + 1))
export MOCK_SITE="$fx/site" MOCK_LF="$fx/lf" MOCK_LF_SECRET=00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff
# the hosted jobs' key (lts-1) and the rented runner's (lts-sitelane-1), each its own secret (the mock: MOCK_LF_KEYS)
LTS1=$(printf '1%.0s' $(seq 64)); SLKEY=$(printf '2%.0s' $(seq 64))
export MOCK_LF_KEYS="{\"lts-1\": \"$LTS1\", \"lts-sitelane-1\": \"$SLKEY\"}"
mkdir -p "$MOCK_SITE" "$MOCK_LF"
python3 -I "$here/tests/mock_site.py" "$PORT" & MOCK=$!
python3 -I "$here/tests/mock_leanfast.py" "$LPORT" & MOCKLF=$!
trap 'kill $MOCK $MOCKLF 2>/dev/null; rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc NO_PROXY=127.0.0.1,localhost no_proxy=127.0.0.1,localhost
export BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0 SITE_LIST_RETRY_SECONDS=0 SITE_MAIN_SYNC=0
export LEANFAST_URL="http://127.0.0.1:$LPORT" LEANFAST_KEY_ID=lts-1 LEANFAST_SECRET=$LTS1 SITE_REMOTE_WAVES=1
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
    "$fx/claim.json" "$fx/out" "$fx/result.json" "$fx/jobstate" "$fx/gh.jobs" "$fx/evil"* "$fx/big"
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
  echo "lts-1:lts-sitelane-1" > "$MOCK_LF/read_grants"   # (lts-api LTS_READ_GRANTS: the hosted key reads the rented key's batches)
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
  LEANFAST_KEY_ID=lts-sitelane-1 LEANFAST_SECRET=$SLKEY \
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
bat() { jq -r --arg s "$1" '.batches[$s] // ""' "$fx/result.json"; }   # (the batch id result.json names for a receipt)
site_reqs() { grep -c . "$MOCK_SITE/requests.log" 2>/dev/null || echo 0; }
main_now() { git --git-dir="$fx/origin.git" rev-parse main; }
# the landing's diff, "A <mode> <blob> <path>" lines (sorted)
landed_diff() { git --git-dir="$fx/origin.git" diff-tree -r --no-renames --no-abbrev --no-commit-id "$1" "$2" | awk -F'\t' '{ split($1, a, " "); print a[5], a[2], a[4], $2 }' | sort; }
blob_of() { printf '%s' "$1" | git hash-object --stdin; }
forge() { jq -c "$1" "$fx/result.json" > "$fx/result.f" && mv "$fx/result.f" "$fx/result.json"; }
nothing_landed() { [[ $(main_now) == "$main0" ]] || fail "$1: landed $(landed_diff "$main0" "$(main_now)")"; }
only_landed() {   # $1 case, then "<path> <content>" pairs: exactly those landed, in one commit on main0
  local c=$1 m want=""; shift; m=$(main_now)
  while (( $# )); do want+="A 100644 $(blob_of "$2") $1"$'\n'; shift 2; done
  [[ $(git --git-dir="$fx/origin.git" rev-parse "$m^") == "$main0" && $(landed_diff "$main0" "$m") == "$(sort <<< "${want%$'\n'}")" ]] || fail "$c: landed $(landed_diff "$main0" "$m")"
}
# evil_batch <id> <path> <content> [<commit>]: a batch the rented runner could make with its key (any bytes, any path, any id)
evil_batch() {
  printf '%s' "$3" > "$fx/evil.$1.lean"; printf '%s\t%s\t1\t%s\n' "$1" "$2" "$fx/evil.$1.lean" > "$fx/evil.$1.m"
  LEANFAST_KEY_ID=lts-sitelane-1 LEANFAST_SECRET=$SLKEY \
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
before=$(site_reqs); nb=$(grep -c . "$MOCK_LF/calls.log" 2>/dev/null)
run_work
(( RC == 0 )) && [[ -s $fx/result.json ]] || fail "work: rc $RC $(tail -5 "$fx/err.work")"
(( $(site_reqs) == before )) || fail "work: the site was called from the rented runner: $(tail -n +$(( before + 1 )) "$MOCK_SITE/requests.log")"
[[ $(main_now) == "$main0" && ! -e $fx/calls ]] || fail "work: pushed, or checked with Lean"
# (result.json: the batch ids of the files sent, the timing and log lines; no verdict, reason, flag or retryAt)
[[ $(bat 11) =~ ^b_[0-9]+$ && $(bat 12) == "$(bat 11)" && $(bat 14) == "$(bat 11)" && -z $(bat 13) && -z $(bat 15) ]] || fail "work: result.json $(cat "$fx/result.json")"
jq -e '(keys == ["batches", "claim", "log", "timing", "v"]) and .v == 2 and (.timing | all(.[]; type == "number")) and (.log | all(.[]; type == "string"))' "$fx/result.json" > /dev/null &&
  ! grep -qiE 'verdict|accepted|rejected|landable|defer|reason|retry|keep|needsLocal|slow|fault' "$fx/result.json" || fail "work: result.json says more than batch ids: $(cat "$fx/result.json")"
# (the work job's every call to the checking server with the rented runner's own key)
! tail -n +$(( nb + 1 )) "$MOCK_LF/calls.log" | jq -e 'select(.key != "lts-sitelane-1")' > /dev/null || fail "work: a call with another key"
(( $(jq -r 'select(.files[].path == "proofs/n1.lean") | 1' "$MOCK_LF/posts.log" 2>/dev/null | grep -c .) == 0 )) || fail "work: a same-claim proof sent"
nb=$(grep -c . "$MOCK_LF/calls.log")
run_land
(( RC == 0 )) || fail "land: rc $RC $(tail -5 "$fx/err.land")"
m1=$(main_now)
[[ $(git --git-dir="$fx/origin.git" rev-list --parents -n 1 "$m1") == "$m1 $main0" ]] || fail "land: not one commit on main"
[[ $(landed_diff "$main0" "$m1") == "$(printf 'A 100644 %s proofs/s2.lean\nA 100644 %s statements/n1.lean\n' "$(blob_of p-s2)" "$(blob_of n1)" | sort)" ]] ||
  fail "land: the landing's diff: $(landed_diff "$main0" "$m1")"
[[ $(git --git-dir="$fx/origin.git" log -1 --format='%an|%s' "$m1") == "github-actions[bot]|[site] 2 files (claim $CL)" ]] || fail "land: the commit: $(git --git-dir="$fx/origin.git" log -1 --format='%an|%s' "$m1")"
# (the land job's own lookups, with the hosted key, through the read grant: reads only, never a renew or a cancel)
tail -n +$(( nb + 1 )) "$MOCK_LF/calls.log" | jq -e 'select(.key == "lts-1" and .method == "GET" and (.path | startswith("/v1/batches/b_")) and .auth)' > /dev/null &&
  ! tail -n +$(( nb + 1 )) "$MOCK_LF/calls.log" | jq -e 'select(.key != "lts-1" or .method != "GET")' > /dev/null || fail "land: no lookup of its own, or not reads only"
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

# 3-4. No content_sha256 (an older gateway), a wrong one, or the job's and its result's not the same: nothing lands;
# back, keeping the place. The job's alone, or its result's alone (the fallback), right: lands.
for mode in nosha badsha splitsha jobbad "badsha jobsha"; do   # (badsha jobsha: the job's wrong, its result's none)
  setup; for m in $mode; do : > "$MOCK_LF/$m"; done
  printf '%s\n' "31 statements/n3.lean alice n3" "32 proofs/s2.lean bob p-s2" | claim
  run_claim; run_work; run_land
  (( RC == 0 )) && [[ $(main_now) == "$main0" ]] || fail "$mode: landed, or rc $RC: $(tail -3 "$fx/err.land")"
  for s in 31 32; do
    [[ $(reported "$s") == "defer not decided by the checks on the rented runner: tried again" ]] && ! jq -e "select(.seq == $s and .keep)" "$MOCK_SITE/reports.log" > /dev/null ||
      fail "$mode: $s $(reported "$s")"
  done
done
grep -q 'is about other bytes than the claim' "$fx/err.land" || fail "splitsha: not said"
for mode in jobsha resultsha; do
  setup; : > "$MOCK_LF/$mode"
  printf '%s\n' "33 statements/n3.lean alice n3" | claim
  run_claim; run_work; run_land
  only_landed "$mode" statements/n3.lean n3
done

# 5. Forged result.json. Each case: a fresh claim of f1 (a new statement) and the proof p-s2, the real work job, then
# its result.json changed as the rented runner could.
forged() {   # $1 a jq filter on result.json (empty: not forged, not landed); $2: content of 51 (default f1)
  setup
  printf '%s\n' "51 statements/f1.lean alice ${2:-f1}" "52 proofs/s2.lean bob p-s2" | claim
  run_claim; run_work; B51=$(bat 51)
  [[ -n $1 ]] || return 0   # (no filter: the caller forges, then lands)
  forge "$1"; run_land
}
keeps() {   # keeps <case> <receipt>...: each back with no try spent, as the land job's own "not decided" (no keep, no flag)
  local c=$1 q; shift
  for q; do
    jq -e --argjson s "$q" 'select(.seq == $s) | .outcome == "defer" and .reason == "not decided by the checks on the rented runner: tried again"
      and .keep == null and .needsLocal == null and .slow == null and .runnerFault == null and .slowPassed == null' "$MOCK_SITE/reports.log" > /dev/null || fail "$c: $q $(reported "$q")"
  done
}
# 5a. fake verdicts and other fields beside the real batch ids (the earlier rows, verdicts, flags, a keep, a retryAt, a
# commit, a bundle, files, a receipt not in the claim): ignored; the server's verdicts, looked up, decide: it rejected
# 51 (rejectme) and accepted 52
forged "" rejectme
forge ".rows = [{seq: 51, outcome: \"landable\", batch: \"$B51\"}, {seq: 52, outcome: \"rejected\", reason: \"forged\"}, {seq: 999, outcome: \"landable\", batch: \"$B51\", path: \".github/workflows/x.yml\"}]
  | .verdicts = {\"51\": \"accepted\", \"52\": \"rejected\"} | .defer = {\"52\": {keep: \"count\", retryAt: \"2099-01-01T00:00:00Z\", needsLocal: true, slow: true}}
  | .commit = \"$main0\" | .bundle = \"x\" | .files = [{path: \"tools/check.sh\", content: \"evil\"}] | .batches[\"999\"] = \"$B51\" | .batches.reason = \"forged\"
  | .timing.verdict = \"accepted\" | .log += [\"landable: everything\"]"; run_land
[[ $(reported 51) == "rejected Lean error: Main.lean:3:1: error: unknown identifier 'foo'" && $(reported 52) == landed* && -z $(reported 999) ]] || fail "5a: $(reported 51) / $(reported 52) / $(reported 999)"
only_landed 5a proofs/s2.lean p-s2
! jq -e 'select(.seq == 52) | .keep or .needsLocal or .slow' "$MOCK_SITE/reports.log" > /dev/null || fail "5a: a forged flag taken"
grep -q 'the rented runner: landable: everything' "$fx/err.land" || fail "5a: its log lines not in the land job's log"
# 5b. other bytes: the runner sends its own bytes under 51's id and path, and names that batch
forged ""
EVB=$(evil_batch s51 statements/f1.lean "evil")
[[ $EVB =~ ^b_[0-9]+$ ]] || fail "5b: no evil batch ($EVB)"
forge ".batches[\"51\"] = \"$EVB\""; run_land
keeps 5b 51; grep -q 'is about other bytes than the claim' "$fx/err.land" || fail "5b: not said"
only_landed 5b proofs/s2.lean p-s2
! git --git-dir="$fx/origin.git" cat-file -e "$(blob_of evil)" 2>/dev/null || fail "5b: the runner's bytes reached origin"
# 5c. other receipts: 51 named with a batch that holds only another receipt's job; 52 with a batch whose s52 job has
# 52's very bytes, at another path (a proof checked against another statement)
forged ""
EVB1=$(evil_batch s52 proofs/s2.lean p-s2); EVB2=$(evil_batch s52 proofs/s3.lean p-s2)
forge ".batches[\"51\"] = \"$EVB1\" | .batches[\"52\"] = \"$EVB2\""; run_land
nothing_landed 5c; keeps 5c 51 52
# 5d. wrong batch ids: one the server does not know, one that is not an id; a number, an object, the receipt under
# another spelling; none at all
forged '.batches = {"51": "b_999", "52": "../v1/capacity"}'
nothing_landed 5d; keeps 5d 51 52
# (a value that is not an id is never asked for: the land job's every request a GET, of a batch only by an id)
! jq -e 'select(.key == "lts-1" and (.method != "GET" or ((.path | startswith("/v1/batches/")) and (.path | sub("[?].*$"; "") | test("^/v1/batches/[A-Za-z0-9_-]{1,80}$") | not))))' "$MOCK_LF/calls.log" > /dev/null ||
  fail "5d: the land job asked for $(jq -c 'select(.key == "lts-1") | .path' "$MOCK_LF/calls.log" | sort -u | tr '\n' ' ')"
forged ""
forge ".batches = {\"51\": 7, \"52\": {\"id\": \"$B51\"}, \"051\": \"$B51\", \" 52\": \"$B51\", \"52.0\": \"$B51\"}"; run_land
nothing_landed 5d2; keeps 5d2 51 52
forged 'del(.batches)'
nothing_landed 5d3; keeps 5d3 51 52
# 5e. over 256 KiB (the size checked before it is parsed): not read, everything back keeping its place
forged ""
head -c 270000 /dev/zero | tr '\0' x > "$fx/big"
jq -c --rawfile big "$fx/big" '.log = [$big]' "$fx/result.json" > "$fx/result.f" && mv "$fx/result.f" "$fx/result.json"; run_land
nothing_landed 5e; keeps 5e 51 52; grep -q 'result.json is over 262144 bytes' "$fx/err.land" || fail "5e: not said"
# 5f. another schema: the earlier rows ({v: 1, rows}), batches as a list, not an object at all: not read
forged '{v: 1, claim: .claim, rows: [.batches | to_entries[] | {seq: (.key | tonumber), outcome: "landable", batch: .value}]}'
nothing_landed 5f; keeps 5f 51 52
forged '.batches = [.batches[]]'
nothing_landed 5f2; keeps 5f2 51 52
forged '[.]'
nothing_landed 5f3; keeps 5f3 51 52
# (a result.json that is a link, even to this claim's own result: not read)
forged ""
mv "$fx/result.json" "$fx/result.real" && ln -s "$fx/result.real" "$fx/result.json" && run_land
nothing_landed 5f4; keeps 5f4 51 52
# 5g. its timing and log lines: whole numbers and printable characters only, 50 lines of 300 characters at most; never
# a decision (both land)
forged '.timing = {started: 1, ended: "2", rounds: 1.5, "Evil key": 3, wall: 42} | .log = (["ok\u0007 é \u001b[31mred"] + [range(60) | "line \(.)"] + [{x: 1}])'
only_landed 5g proofs/s2.lean p-s2 statements/f1.lean f1
grep -q "the rented runner's timing: started=1 wall=42$" "$fx/err.land" && grep -q 'the rented runner: ok  \[31mred$' "$fx/err.land" &&
  grep -q 'the rented runner: line 48$' "$fx/err.land" && ! grep -q 'the rented runner: line 49$' "$fx/err.land" || fail "5g: $(grep 'rented runner' "$fx/err.land" | head -3)"
# 5h. another claim's result.json: not read
forged '.claim = "c20260101000000123"'
nothing_landed 5h; grep -q "not this claim's" "$fx/err.land" || fail "5h: not said"; keeps 5h 51 52

# 5i. the claim's very bytes, at its path, under its id, but checked against a commit not on main (env_commit): the
# server's doing (r_verdict: r_infra, a commit it cannot fetch), not landed; or without env_pinned: not landed, for a hosted runner
forged ""
EVB=$(evil_batch s51 statements/f1.lean f1 "$(printf 'e%.0s' $(seq 40))")
forge ".batches[\"51\"] = \"$EVB\""; run_land
only_landed 5i proofs/s2.lean p-s2
[[ $(reported 51) == "defer the checking server did not say which main it checked against ($(printf 'e%.0s' $(seq 40))): tried again" ]] || fail "5i: $(reported 51)"
forged ""
: > "$MOCK_LF/unpinned"; EVB=$(evil_batch s51 statements/f1.lean f1); rm -f "$MOCK_LF/unpinned"
forge ".batches[\"51\"] = \"$EVB\""; run_land
only_landed 5j proofs/s2.lean p-s2
jq -e 'select(.seq == 51 and .outcome == "defer" and .needsLocal == true)' "$MOCK_SITE/reports.log" > /dev/null || fail "5j: $(reported 51)"

# 5k. a proof that replaces one on main (the server's accept lands only a new file: for a hosted runner), and a proof
# whose statement is in the same claim, named with a batch holding the server's real accept of its bytes: the work job
# could not have sent it (r_settle), so that batch is never read: back keeping its place
setup
printf '%s\n' "51 statements/f1.lean alice f1" "52 proofs/s2.lean bob p-s2" "54 proofs/s3.lean carol p-s3" "55/s51 proofs/f1.lean alice p-f1" | claim
run_claim; run_work
[[ -n $(bat 54) && -z $(bat 55) ]] || fail "5k: the work job's own result: $(cat "$fx/result.json")"
EVB=$(evil_batch s55 proofs/f1.lean p-f1)
forge ".batches[\"55\"] = \"$EVB\""
run_land
(( RC == 0 )) || fail "5k: rc $RC $(tail -3 "$fx/err.land")"
only_landed 5k proofs/s2.lean p-s2 statements/f1.lean f1
jq -e 'select(.seq == 54 and .outcome == "defer" and .needsLocal == true)' "$MOCK_SITE/reports.log" > /dev/null || fail "5k: 54 $(reported 54)"
keeps 5k 55; ! grep -q "proofs/f1.lean (receipt 55): batch" "$fx/err.land" || fail "5k: 55's batch read"
# 5l. a rejection the server made against a statement other than the one this claim meant (main moved after the claim:
# the runner names a batch checked at the new main): the server's doing (r_verdict: r_infra), never a rejection
setup
printf '%s\n' "51 statements/f1.lean alice f1" "52 proofs/s2.lean bob p-s2 rejectme" | claim
run_claim; run_work
echo "s2, restated" > "$fx/seed/statements/s2.lean"; git -C "$fx/seed" commit -qam "s2 restated"; git -C "$fx/seed" push -q "file://$fx/origin.git" main
EVB=$(evil_batch s52 proofs/s2.lean "p-s2 rejectme" "$(main_now)")
forge ".batches[\"52\"] = \"$EVB\""; run_land
[[ $(reported 52) == "defer a prerequisite the checking server checked it against is not the one this claim meant: checked again" ]] || fail "5l: $(reported 52)"
[[ $(reported 51) == landed* ]] || fail "5l: 51 $(reported 51)"

# 5m. the server's real accept of a proof whose log mentions sorry: not landed, for a hosted runner
setup
printf '%s\n' "51 statements/f1.lean alice f1" "52 proofs/s2.lean bob p-s2 sorrywarn" | claim
run_claim; run_work; run_land
only_landed 5m statements/f1.lean f1
jq -e 'select(.seq == 52 and .outcome == "defer" and .needsLocal == true)' "$MOCK_SITE/reports.log" > /dev/null || fail "5m: $(reported 52)"

# 5n. no read grant (lts-api's LTS_READ_GRANTS without it): the hosted key cannot read the rented key's batches (404):
# nothing lands, everything back keeping its place. A grant for another owner is none either
for g in "" "lts-1:someone-else"; do
  setup
  printf '%s\n' "51 statements/f1.lean alice f1" "52 proofs/s2.lean bob p-s2" | claim
  run_claim; run_work
  if [[ -n $g ]]; then echo "$g" > "$MOCK_LF/read_grants"; else rm -f "$MOCK_LF/read_grants"; fi
  run_land
  (( RC == 0 )) || fail "5n ($g): rc $RC $(tail -3 "$fx/err.land")"
  nothing_landed "5n ($g)"; keeps "5n ($g)" 51 52
  grep -q 'the checking server did not give batch' "$fx/err.land" || fail "5n ($g): not said"
done

# 5o. The server's deferrals, mapped by the land job (r_verdict, as for a claim checked whole) from the batch ids alone:
# a Lean timeout (a second try: slow), a fault after Lean ran (runnerFault), a job cancelled before it started (the
# server's doing: no flag), a lint failure (for a hosted runner), a file owed a check alone (never sent: for a hosted
# runner, nothing looked up), and an accept after a runner failure that goes back for another reason (slowPassed: its
# statement changed on main after the check)
setup
printf '%s\n' "41 statements/d1.lean alice slowpoke" "42 statements/d2.lean bob flaky" "43 statements/d3.lean carol noverdict" \
  "44 statements/d4.lean dave lintbad" "45 statements/d5.lean erin d5" "46 proofs/s2.lean fred p-s2" | claim
jq 'map(if .seq == 45 then .slow = 1 elif .seq == 46 then .runnerFaults = 1 else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
run_claim; run_work
[[ -z $(bat 45) && -n $(bat 41) && -n $(bat 46) ]] || fail "5o: the work job's own result: $(cat "$fx/result.json")"
echo "s2, restated" > "$fx/seed/statements/s2.lean"; git -C "$fx/seed" commit -qam "s2 restated"; git -C "$fx/seed" push -q "file://$fx/origin.git" main
m5o=$(main_now)
run_land
(( RC == 0 )) && [[ $(main_now) == "$m5o" ]] || fail "5o: rc $RC, landed $(landed_diff "$m5o" "$(main_now)") $(tail -3 "$fx/err.land")"
q() { jq -c --argjson s "$1" 'select(.seq == $s) | {outcome, slow, runnerFault, slowPassed, needsLocal, keep}' "$MOCK_SITE/reports.log"; }
[[ $(q 41) == '{"outcome":"defer","slow":true,"runnerFault":null,"slowPassed":null,"needsLocal":true,"keep":null}' ]] || fail "5o: slow $(q 41)"
[[ $(q 42) == '{"outcome":"defer","slow":null,"runnerFault":true,"slowPassed":null,"needsLocal":null,"keep":null}' ]] || fail "5o: runnerFault $(q 42)"
[[ $(q 43) == '{"outcome":"defer","slow":null,"runnerFault":null,"slowPassed":null,"needsLocal":null,"keep":null}' &&
   $(reported 43) == "defer the checking server did not run its check (cancelled): tried again" ]] || fail "5o: not run $(q 43) $(reported 43)"
[[ $(q 44) == '{"outcome":"defer","slow":null,"runnerFault":null,"slowPassed":null,"needsLocal":true,"keep":null}' &&
   $(reported 44) == "defer needs hosted runner: the checking server's lint failed"* ]] || fail "5o: lint $(q 44) $(reported 44)"
[[ $(q 45) == '{"outcome":"defer","slow":null,"runnerFault":null,"slowPassed":null,"needsLocal":true,"keep":null}' &&
   $(reported 45) == "defer needs hosted runner: owed a check alone"* ]] || fail "5o: alone $(q 45) $(reported 45)"
[[ $(jq -c 'select(.seq == 46) | {outcome, slowPassed}' "$MOCK_SITE/reports.log") == '{"outcome":"defer","slowPassed":true}' ]] || fail "5o: slowPassed $(q 46) $(reported 46)"
! grep -q 'statements/d5.lean (receipt 45): batch' "$fx/err.land" || fail "5o: a file never sent looked up"
for s in 41 42 43 44 45 46; do (( $(nrep "$s") == 1 )) || fail "5o: receipt $s reported $(nrep "$s") times"; done

# 5p. The work job's batches: at most 40 files each (SPLIT_PART_MAX: the rented key's cap on open jobs; also when its key
# could take more, 100 open), sized by the room its key has left when the capacity answer names it (key.room: 40 open
# and 150 files a minute; 10 open; 20 files in the "minute", here 3 s), so never refused for its key's caps; and a 429
# (the queue full) waited out by its Retry-After (clamped to 5 s at least), then sent again. Every file lands.
for caps in "40 150" "100 500" "10 150" "40 20 rate" "40 150 full"; do
  setup
  read -r mo pm full <<< "$caps"
  echo "{\"lts-sitelane-1\": [$mo, $pm]}" > "$MOCK_LF/keycaps"
  [[ $full != rate ]] || { echo 3 > "$MOCK_LF/ratewindow"; full=""; }
  [[ -z $full ]] || { echo 1 > "$MOCK_LF/full"; echo 1 > "$MOCK_LF/retryafter"; }
  for n in $(seq 1 45); do echo "$(( 500 + n )) statements/q$n.lean alice q$n"; done | claim
  run_claim
  SITE_REMOTE_ROOM_SECONDS=1 run_work
  (( RC == 0 )) || fail "5p ($caps): rc $RC $(tail -3 "$fx/err.work")"
  big=$(jq -r '.files | length' "$MOCK_LF/posts.log" | sort -n | tail -1)
  sent=$(jq -r '.files[].id' "$MOCK_LF/posts.log" | sort -u | grep -c .)
  (( big <= (mo < pm ? (mo < 40 ? mo : 40) : (pm < 40 ? pm : 40)) && sent == 45 )) || fail "5p ($caps): batches of up to $big files, $sent receipts sent"
  (( $(jq -r '.batches | length' "$fx/result.json") == 45 )) || fail "5p ($caps): result.json $(jq -c '.batches | length' "$fx/result.json")"
  ! jq -e 'select(.key == "lts-sitelane-1")' "$MOCK_LF/refused.log" > /dev/null 2>&1 || fail "5p ($caps): refused for its key's caps: $(head -3 "$MOCK_LF/refused.log")"
  [[ -z $full ]] || grep -q "the checking server's queue is full .*again in 5s" "$fx/err.work" || fail "5p ($caps): the 429 not waited out"
  run_land
  (( RC == 0 && $(landed_diff "$main0" "$(main_now)" | grep -c .) == 45 )) || fail "5p ($caps): rc $RC, landed $(landed_diff "$main0" "$(main_now)" | grep -c .) $(tail -3 "$fx/err.land")"
done

# 6. The work job failed or was cancelled: every file back, keeping its place (its stored needsLocal kept), whatever
# result.json says; then a rerun reports nothing twice.
for w in failure cancelled; do
  setup
  printf '%s\n' "61 statements/g1.lean alice g1" "62 proofs/s2.lean bob p-s2" | claim
  jq 'map(if .seq == 62 then . + {needsLocal: true} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
  run_claim; run_work
  [[ -n $(bat 61) ]] || fail "6 $w: the work job's own result: $(cat "$fx/result.json")"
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
printf '{"v": 2, "claim": "%s", "batches": {}}\n' "$CL" > "$fx/result.json"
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
# (its own key on the checking server, lts-sitelane-1, and only that: never the hosted jobs' LEANFAST_KEY_ID)
assert set(re.findall(r"secrets\.([A-Za-z0-9_]+)", t)) == {"LEANFAST_SITELANE_KEY_ID", "LEANFAST_SITELANE_SECRET"}, re.findall(r"secrets\.\w+", t)
# (the environment rented-check holds that key's secrets: only the work job names it, or them; the claim and land jobs
# use the hosted key, lts-1)
assert wk.get("environment") == "rented-check", wk.get("environment")
for j in J:
    if j != "site_work":
        assert "environment" not in J[j] and not re.search(r"LEANFAST_SITELANE_|rented-check", json.dumps(J[j])), j
assert set(re.findall(r"secrets\.([A-Za-z0-9_]+)", json.dumps(J["site_claim"]))) == {"LEANFAST_KEY_ID", "LEANFAST_SECRET"}
env = [s for s in wk["steps"] if s.get("name") == "The claim's checks on the checking server"][0]["env"]
assert env["LEANFAST_KEY_ID"] == "${{ secrets.LEANFAST_SITELANE_KEY_ID }}" and env["LEANFAST_SECRET"] == "${{ secrets.LEANFAST_SITELANE_SECRET }}", env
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
# (the land job reads the rented key's batches with its own key, through the server's read grant)
assert set(re.findall(r"secrets\.([A-Za-z0-9_]+)", lt)) == {"LEANFAST_KEY_ID", "LEANFAST_SECRET"}, re.findall(r"secrets\.\w+", lt)
assert step["env"]["LEANFAST_KEY_ID"] == "${{ secrets.LEANFAST_KEY_ID }}" and step["env"]["LEANFAST_SECRET"] == "${{ secrets.LEANFAST_SECRET }}", step["env"]
# (the land job never runs anything of the rented runner's: main's tools from its own checkout of main, run as
# tools/<script> from the workspace; the downloads go to runner.temp, apart from it, and are named to the tools only as
# data, SITE_SPLIT_CLAIM and SITE_SPLIT_RESULT: never sourced, run, evaluated, made executable or used as a directory)
co = [s for s in ld["steps"] if str(s.get("uses", "")).startswith("actions/checkout")]
assert len(co) == 1 and ld["steps"][0] is co[0] and co[0]["with"]["ref"] == "main" and co[0]["with"]["persist-credentials"] is False, co
assert all(s["with"]["path"].startswith("${{ runner.temp }}/split/") for s in dl), dl
for s in ld["steps"]:
    assert "working-directory" not in s and "shell" not in s, s
    assert set(s) <= {"name", "uses", "with", "if", "env", "run", "continue-on-error"}, s
    if "uses" in s:
        assert s["uses"] in ("actions/checkout@v4", "actions/download-artifact@v4"), s["uses"]
        continue
    r = s.get("run", "")
    data = r.replace('SITE_SPLIT_CLAIM="$D/claim/claim.json"', "").replace('SITE_SPLIT_RESULT="$D/result/result.json"', "")
    assert "$D/claim" not in data and "$D/result" not in data and "split/claim" not in data and "split/result" not in data, r
    assert not re.search(r"(^|[;&|(\s])(source|eval|exec|\.|chmod|python3?|node|sh|zsh)\s", r), r
    assert re.findall(r"\bbash\b[^\n]*", r) in ([], ["bash tools/site_batch.sh"]), re.findall(r"\bbash\b[^\n]*", r)
    assert not re.search(r"\$\{?\{?\s*(steps|needs)\.[^}]*outputs\.[^}]*\}\}[^\n]*\|\s*(bash|sh)", r), r
# CI runs this script
assert "bash tests/test_site_lane_split.sh" in open(sys.argv[2]).read()
PY

# 12b. The land job's tools never run what the downloads hold: claim.json and result.json (SITE_SPLIT_CLAIM and
# SITE_SPLIT_RESULT) are named only in tools/site_split.sh, and its functions that read them (split_load, split_restore,
# split_batches, split_gate) pass them only to jq, stat, sha256sum (split_sha) and file tests; no tool of the split
# evaluates anything, and each sources only main's own tools, by their fixed paths.
python3 -I - "$here/tools" <<'PY' || fail "12b: the land job's tools could run what the downloads hold"
import re, sys, os
T = sys.argv[1]
src = {n: open(os.path.join(T, n)).read() for n in ("site_split.sh", "site_batch.sh", "site_batch_remote.sh", "batch_lib.sh")}
for n, t in src.items():
    code = [l.split(" #", 1)[0] for l in t.splitlines() if not l.lstrip().startswith("#")]
    for l in code:
        assert not re.search(r"(^|[;&|({\s])eval\s", l), (n, l)
        for m in re.finditer(r"\bsource\s+(\S+)|(?:^|[;&|]|\b(?:then|do|else))\s*\.\s+(\S+)", l):
            assert re.fullmatch(r'"\$ROOT/tools/[a-z_]+\.sh"', m.group(1) or m.group(2)), (n, l)
        if n != "site_split.sh":
            assert "SITE_SPLIT_CLAIM" not in l and "SITE_SPLIT_RESULT" not in l, (n, l)
t = src["site_split.sh"]
def body(f):
    m = re.search(r"^%s\(\) \{\n(.*?)^\}" % f, t, re.S | re.M); assert m, f; return m.group(1)
ok_use = re.compile(r"""(\bjq\b|\bstat -c %s --|\bsplit_sha\b|\bsplit_batches\b)[^|;]*"\$(f|rf|SITE_SPLIT_CLAIM)"|'\s+"\$(f|rf|SITE_SPLIT_CLAIM)"|\[\[ [^]]*\$(f|rf)\b""")
for f in ("split_load", "split_restore", "split_batches", "split_gate"):
    b = body(f)
    assert not re.search(r"\b(source|eval|exec|bash|sh -c|python3?|node|chmod|cd)\b|\$\(<|(^|[;&|]\s*)\.\s", b), f
    for l in b.replace("\\\n", " ").splitlines():   # (a command continued on the next line: one line)
        l = l.split(" #", 1)[0]
        if re.search(r"\$\{?(f|rf)\b|\$SITE_SPLIT_(CLAIM|RESULT)", l) and not re.search(r"^\s*local ", l):
            assert ok_use.search(l), (f, l)
            assert not re.search(r'(^|[;&|]\s*|\$\()\s*"?\$\{?(f|rf|SITE_SPLIT_CLAIM|SITE_SPLIT_RESULT)\b', l), (f, l)
PY

(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "site lane split: all checks passed"
