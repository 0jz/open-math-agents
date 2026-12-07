# shellcheck shell=bash disable=SC2034,SC2153,SC2154  # (sourced by tools/site_batch.sh under SITE_SPLIT: its globals)
# The site lane split: one claim of a site lane's run (batch-pr.yml, input lane) in four jobs, so that the rented
# (self-hosted) runner holds no write access, no OIDC token and nothing that can land a file. On only for a lane's run
# with the repository variables SITE_LANE_SPLIT=1 and RENTED_RUNNER_LABEL; otherwise batch-pr.yml's batch job runs as
# before and nothing here is read. tools/site_batch.sh, with SITE_SPLIT set, runs one part of one claim:
#   claim  (site_claim: GitHub-hosted; contents: read, id-token: write) the site's index of main, the checking server's
#          room, the claim (noLocal), and every rule decided before the checks (landed earlier, receipt numbers, on main
#          already, the same path twice, filed early, the filing order with the open-batch map), on a hosted runner.
#          The claim (the site's answer, as it was) and those decisions go to claim.json, whose sha256 is a job output:
#          a later job cannot change a job's outputs, so that digest anchors everything the others read of the claim
#          (an artifact can be replaced by any job of the run, the rented one included). A file whose name has a
#          character other than [A-Za-z0-9_.-] goes back for a hosted runner at once (needs hosted runner, needsLocal):
#          the split never lands one. Nothing left for the checking server (every file decided or waiting): the claim
#          is finished here (reported, credited) and no other job runs but the lane's restart. A failure after the
#          claim and before claim.json (or the claim's report) is written: every file not decided goes back, keeping
#          its place (split_claim_exit), unless the receipt numbers are reused (exit 5: nothing reported, as before).
#   renew  (site_renew: GitHub-hosted; id-token: write, actions: read) the claim's lease, every SITE_RENEW_SECONDS,
#          while the work job runs: it stops once the jobs API shows that job completed, the claim holds nothing any
#          more, or at SITE_SPLIT_RENEW_UNTIL (the work job's time limit and 15 minutes).
#   work   (site_work: the rented runner; permissions: {}, the LEANFAST secrets only) claim.json checked against the
#          digest, then the claim's files on the checking server (tools/site_batch_remote.sh, land mode, no waves),
#          exactly as a rented lane did, and result.json written: for each file the claim job left undecided,
#          "landable" (its server batch), "rejected" (the reason, its batch) or "defer" (reason, retryAt and the
#          flags slow, runnerFault, slowPassed, needsLocal). No token, no call to the site, no landing, no credit: each
#          stops the run (split_forbidden). A file whose statement is in the same claim is not checked (the server
#          checks against main, where that statement is not yet): it goes back, keeping its place, for a later claim.
#   land   (site_land: GitHub-hosted; contents: write, id-token: write, actions: write) claim.json checked against the
#          digest; the claim's lease renewed and only the files it still holds kept (none: reported already, or
#          lapsed: nothing to do, so a rerun never reports twice); then result.json, read as data only, and only when
#          the work job succeeded: a file lands only through split_gate (below), and the landing commit is built here,
#          from the claim's bytes, on main as fetched here, and its diff checked before the push (split_diff_ok). Then
#          the report and the credit, as before. A work job that failed, was cancelled or timed out, or a result.json
#          missing or unreadable: every file not decided goes back, keeping its place, with its stored needsLocal.
# What the rented runner says is never taken on its word: a landable or rejected file is looked up on the checking
# server by this job itself (split_lookup), a deferral only defers (bounded, its flags only route a file to a hosted
# runner or count a second try; never a keep, never a rejection), and anything else goes back keeping its place.
# A file of the claim lands only when all of these hold (split_lookup, plan(), split_diff_ok):
#   - it is a receipt of the verified claim.json, at its path there, and that path matches LAND_RE;
#   - the server's batch the runner named has exactly one job for it (id s<seq>, at that path), done, and its result's
#     content_sha256 (lts-api: sha256 of the content it received) is the sha256 of the claim's bytes (no
#     content_sha256: not landable, back keeping its place);
#   - verdict accepted, parity "reviewed" with its checks, env_pinned, no sorry in a proof's or reduction's log
#     (r_parity, r_pinned), a new file (status A), its prerequisite not a file of this claim still off main, and its
#     env_commit a commit of main that contains the claim's START (r_env_ok);
#   - plan() at the live tip: unchanged since START, its prerequisites at env_commit, at the tip and at START the same
#     (r_ctx_same), the review flags, the order of the claim's own files;
#   - the commit pushed has main as fetched for its one parent, and its diff is exactly those files, added, with the
#     claim's blobs.
# A rejection lands nothing; it is reported only when the same lookup shows the server rejected those very bytes
# against the prerequisites this claim meant (r_ctx_rej); else the file goes back keeping its place.
# Env: SITE_SPLIT_CLAIM (claim.json: written by claim, read by the others), SITE_SPLIT_SHA256 (its digest, the claim
# job's output), SITE_SPLIT_RESULT (result.json: written by work, read by land), SITE_SPLIT_WORK (land: the work job's
# result, success, failure, cancelled or skipped), SITE_SPLIT_OUT (claim: the job's outputs, "key=value" lines),
# SITE_SPLIT_RUN_ID and SITE_SPLIT_WORK_JOB (renew: the run and the work job's name, for the jobs API),
# SITE_SPLIT_RENEW_UNTIL (renew: epoch seconds), SITE_SPLIT_POLL_SECONDS (renew: 15).

# the paths the split may land (no quote, unlike tools/site_batch.sh SUB_RE: a hosted runner takes those)
LAND_RE='^(proofs|statements|reductions)/[A-Za-z0-9_.-]+\.lean$'
declare -ga SPLIT_PRE=() SPLIT_OK=() SPLIT_GONE=()   # (indexed: [i] is the file index)

split_sha() { sha256sum < "$1" | cut -c1-64; }
# split_out <key=value>...: the claim job's outputs (SITE_SPLIT_OUT)
split_out() { [[ -z ${SITE_SPLIT_OUT:-} ]] || printf '%s\n' "$@" >> "$SITE_SPLIT_OUT"; }
# split_forbidden <what>: SITE_SPLIT=work reached something only a trusted job may do: the run stops (also when this
# is called in a command substitution: TERM to the run itself), and no result.json is written (split_result)
split_forbidden() {
  log "error: SITE_SPLIT=work (the rented runner): $1: stopped; nothing is sent to the site, landed or reported from here"
  : > "$BC/split.forbidden" 2>/dev/null
  kill -TERM "$$" 2>/dev/null
  exit 1
}

# split_load (work, land, renew): claim.json, checked against the claim job's digest (SITE_SPLIT_SHA256) before
# anything of it is read: CLAIM, SPLIT_START, MAIN_AT, SPLIT_AT, SPLIT_DEADLINE, SPLIT_ANS (the site's answer)
split_load() {
  local f=${SITE_SPLIT_CLAIM:-} want=${SITE_SPLIT_SHA256:-} got
  [[ -n $f && -f $f && -r $f ]] || die "SITE_SPLIT=$SPLIT: claim.json (SITE_SPLIT_CLAIM) cannot be read: nothing done"
  [[ $want =~ ^[0-9a-f]{64}$ ]] || die "SITE_SPLIT=$SPLIT: no digest of claim.json (SITE_SPLIT_SHA256): nothing done"
  got=$(split_sha "$f") || die "SITE_SPLIT=$SPLIT: claim.json cannot be read: nothing done"
  [[ $got == "$want" ]] || die "SITE_SPLIT=$SPLIT: claim.json is not the claim job's (sha256 $got, the claim job's $want): nothing done"
  jq -e '.v == 1 and (.claim | type == "string" and test("^c[0-9]{15,24}$")) and (.start | type == "string" and test("^[0-9a-f]{40}$"))
         and (.main | type == "string") and (.claimedAt | type == "number") and (.deadline | type == "number")
         and (.answer.files | type == "array") and (.state | type == "array") and ((.state | length) == (.answer.files | length))' "$f" > /dev/null 2>&1 ||
    die "SITE_SPLIT=$SPLIT: claim.json is not readable: nothing done"
  CLAIM=$(jq -r '.claim' "$f"); SPLIT_START=$(jq -r '.start' "$f"); MAIN_AT=$(jq -r '.main' "$f")
  SPLIT_AT=$(jq -r '.claimedAt | floor' "$f"); SPLIT_DEADLINE=$(jq -r '.deadline | floor' "$f")
  SPLIT_ANS=$(jq -c '.answer' "$f")
  [[ $SPLIT_AT =~ ^[0-9]+$ && $SPLIT_DEADLINE =~ ^[0-9]+$ ]] || die "SITE_SPLIT=$SPLIT: claim.json's times are not readable"
}

# split_restore (work, land): the claim job's decisions, back from claim.json (index for index with the claim's files)
split_restore() {
  local i=0 v r t w s k l n
  jq -r '.state[] | [.verdict, .reason, .retry, .wait, .status, .kind, .landedAt, .needLoc] | map(tostring | gsub("[\u001f\n\r]"; " ")) | join("\u001f")' \
    "$SITE_SPLIT_CLAIM" > "$BC/split.state" 2> /dev/null || die "claim.json: the claim job's decisions cannot be read"
  while IFS=$'\x1f' read -r v r t w s k l n; do
    case $v in "" | rejected | defer) ;; accepted) [[ $l =~ ^[0-9a-f]{40}$ ]] || die "claim.json: file $i accepted without its landing" ;;
      *) die "claim.json: file $i: verdict '$v'" ;; esac
    [[ ( -z $t || $t =~ ^[0-9]{1,12}$ ) && ( -z $w || $w == 1 ) && $s =~ ^[AMU]$ && ( -z $k || $k =~ ^(statements|reductions|proofs)$ ) &&
       ( -z $l || $l =~ ^[0-9a-f]{40}$ ) && ( -z $n || $n == 1 ) ]] || die "claim.json: the claim job's decision for file $i is not readable"
    (( i < N )) || die "claim.json: more decisions than files"
    VERDICT[$i]=$v; REASON[$i]=$r; STATUS[$i]=$s; KIND[$i]=$k
    [[ -z $t ]] || RETRY[$i]=$t
    [[ -z $w ]] || WAIT[$i]=1
    [[ -z $l ]] || LANDED_AT[$i]=$l
    [[ -z $n ]] || NEEDLOC[$i]=1
    [[ -z $v && -z $w ]] || SPLIT_PRE[$i]=1
    i=$(( i + 1 ))
  done < "$BC/split.state"
  (( i == N )) || die "claim.json: $i decisions for $N files"
}

# split_left (claim): 0 when a file is left for the checking server. First, a file whose name the split never lands
# (LAND_RE) goes back for a hosted runner
split_left() {
  local i left=1
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} ]] || continue
    if [[ ! ${PATHS[$i]} =~ $LAND_RE ]]; then needs_hosted "$i" "its name has a character the site lane split does not land"; continue; fi
    left=0
  done
  defer_dependents
  return $left
}
# split_claim (claim): claim.json handed over (and the run ends), or, with nothing for the checking server, the claim
# finished in this job (the outputs say so: no work job, no land but the lane's restart)
split_claim() {
  if split_left; then split_handoff; exit 0; fi
  split_out claimed=1 work=0 "claim=$CLAIM"
  log "claim $CLAIM: nothing for the checking server: finished here"
}
split_handoff() {
  local f=${SITE_SPLIT_CLAIM:-} i sha
  [[ -n $f ]] || die "SITE_SPLIT=claim: no SITE_SPLIT_CLAIM"
  : > "$BC/split.state.l" || die "cannot write $BC/split.state.l"
  for (( i = 0; i < N; i++ )); do
    jq -nc --arg v "${VERDICT[$i]}" --arg r "${REASON[$i]}" --arg t "${RETRY[$i]:-}" --arg w "${WAIT[$i]:-}" --arg s "${STATUS[$i]}" \
      --arg k "${KIND[$i]}" --arg l "${LANDED_AT[$i]:-}" --arg n "${NEEDLOC[$i]:-}" \
      '{verdict: $v, reason: $r, retry: $t, wait: $w, status: $s, kind: $k, landedAt: $l, needLoc: $n}' >> "$BC/split.state.l" || die "cannot write the claim's state"
  done
  printf '%s' "$ans" > "$BC/split.answer.json" || die "cannot write the claim"
  jq -n --arg c "$CLAIM" --arg s "$START" --arg m "${MAIN_AT:-}" --argjson at "$SPLIT_AT" --argjson d "$deadline" \
    --slurpfile a "$BC/split.answer.json" --slurpfile st "$BC/split.state.l" \
    '{v: 1, claim: $c, start: $s, main: $m, claimedAt: $at, deadline: $d, answer: $a[0], state: $st}' > "$f.tmp" &&
    mv -f "$f.tmp" "$f" || die "cannot write $f"
  sha=$(split_sha "$f") && [[ $sha =~ ^[0-9a-f]{64}$ ]] || die "cannot read $f back"
  split_out claimed=1 work=1 "claim=$CLAIM" "sha256=$sha" "claimed_at=$SPLIT_AT" || die "cannot write the job's outputs"
  SPLIT_HANDED=1
  log "claim $CLAIM: $N files handed to the checks on the rented runner (claim.json, sha256 $sha)"
}
# split_claim_trap (the claim job's EXIT trap, from the claim on): the renewal stopped, the server's batches cancelled,
# then split_claim_exit with the run's exit status
split_claim_trap() { local rc=$?; renewal_stop; r_exit; split_claim_exit "$rc"; }
# split_claim_exit <exit status> (the claim job's EXIT trap): claimed, and neither handed over nor reported: the files
# not decided go back, keeping their place (receipt numbers reused, exit 5: nothing, as without the split)
split_claim_exit() {
  local rc=$1 i r
  [[ -n ${SPLIT_TAKEN:-} && -z ${SPLIT_HANDED:-} && -z ${REPORT_SENT:-} ]] || return 0
  (( rc != 5 )) || return 0
  log "the claim job stopped (exit $rc) before the claim was handed over or reported: its files go back, keeping their place"
  for (( i = 0; i < N; i++ )); do
    [[ -n ${VERDICT[$i]} ]] || keep_place "$i" "the claim's job stopped before its checks: tried again"
  done
  r=$(results) && [[ $r != "[]" ]] || return 0
  queue_api "$(jq -nc --arg c "$CLAIM" --argjson r "$r" '{action: "report", claim: $c, results: $r}')" > /dev/null ||
    log "the files could not be given back (the claim lapses)"
}

# split_result (work): result.json, for the files the claim job left undecided
split_result() {
  local f=${SITE_SPLIT_RESULT:-} i rows=""
  [[ -n $f ]] || die "SITE_SPLIT=work: no SITE_SPLIT_RESULT"
  [[ ! -e $BC/split.forbidden ]] || die "SITE_SPLIT=work: stopped earlier: no result.json"
  for (( i = 0; i < N; i++ )); do
    [[ -z ${SPLIT_PRE[$i]:-} ]] || continue
    if [[ ${VERDICT[$i]} == accepted && -z ${LANDED_AT[$i]:-} ]]; then
      rows+=$(jq -nc --argjson s "${SEQ[$i]}" --arg b "${RBAT[$i]:-}" '{seq: $s, outcome: "landable", batch: $b}')
    elif [[ ${VERDICT[$i]} == rejected ]]; then
      rows+=$(jq -nc --argjson s "${SEQ[$i]}" --arg r "${REASON[$i]}" --arg b "$([[ ${RSTATE[$i]:-} == got ]] && echo "${RBAT[$i]:-}")" \
        '{seq: $s, outcome: "rejected", reason: $r, batch: $b}')
    elif [[ ${VERDICT[$i]} == defer ]]; then
      rows+=$(jq -nc --argjson s "${SEQ[$i]}" --arg r "${REASON[$i]}" --arg t "$(date -u -d "@${RETRY[$i]:-$(( $(date +%s) + 900 ))}" +%Y-%m-%dT%H:%M:%SZ)" \
        --arg w "${SLOWREP[$i]:-}" --arg f "${RUNREP[$i]:-}" --arg p "${PASSED[$i]:-}" --arg nl "$(needs_lean "$i" && echo 1)" \
        '{seq: $s, outcome: "defer", reason: $r, retryAt: $t} + (if $w == "" then {} else {slow: true} end)
         + (if $f == "" then {} else {runnerFault: true} end) + (if $p == "" then {} else {slowPassed: true} end)
         + (if $nl == "" then {} else {needsLocal: true} end)')
    else
      rows+=$(jq -nc --argjson s "${SEQ[$i]}" --arg r "${REASON[$i]:-not decided}" '{seq: $s, outcome: "fault", reason: $r}')
    fi
    rows+=$'\n'
  done
  jq -sc --arg c "$CLAIM" '{v: 1, claim: $c, rows: .}' <<< "$rows" > "$f.tmp" && mv -f "$f.tmp" "$f" || die "cannot write $f"
  log "result.json: $(jq -r '[.rows[].outcome] | group_by(.) | map("\(length) \(.[0])") | join(", ")' "$f")"
}

# split_gate (land): only the files the claim still holds; result.json's rows looked up and gated; the rest back,
# keeping their place
split_gate() {
  local i rans held rf=${SITE_SPLIT_RESULT:-} work=${SITE_SPLIT_WORK:-} usable=0 row o b
  rans=$(queue_api "$(jq -nc --arg c "$CLAIM" '{action: "renew", claim: $c}')") ||
    die "the site's renewal failed: nothing landed or reported (a rerun of this job tries again; else the claim lapses)"
  held=$(jq -r '.held[]? | numbers' <<< "$rans" 2> /dev/null) || held=""
  if [[ -z $held ]]; then log "the claim $CLAIM holds nothing any more (reported already, or its lease lapsed): nothing to land or report"; exit 0; fi
  for (( i = 0; i < N; i++ )); do
    grep -qxF -- "${SEQ[$i]}" <<< "$held" && continue
    SPLIT_GONE[$i]=1; REPORTED[$i]=1   # (not this claim's any more: neither landed nor reported)
  done
  if [[ $work != success ]]; then log "the work job ended ${work:-without a result}: result.json not read"
  elif [[ -z $rf || ! -f $rf || ! -r $rf ]]; then log "no result.json from the work job"
  elif ! jq -e --arg c "$CLAIM" '.v == 1 and .claim == $c and (.rows | type == "array") and all(.rows[]; type == "object")' "$rf" > /dev/null 2>&1; then
    log "result.json is not readable, or not this claim's"
  else usable=1; fi
  (( usable )) || log "every file of the claim not decided goes back, keeping its place"
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} && -z ${SPLIT_GONE[$i]:-} ]] || continue
    if (( usable )); then
      # (one row for the receipt, or none: two rows for one receipt are no answer)
      row=$(jq -c --argjson s "${SEQ[$i]}" '[.rows[] | select(.seq == $s)] | if length == 1 then .[0] else empty end' "$rf" 2> /dev/null) || row=""
      [[ -n $row ]] || row='{}'
      o=$(jq -r '.outcome // "" | strings' <<< "$row" 2> /dev/null) || o=""
      b=$(jq -r '.batch // "" | strings' <<< "$row" 2> /dev/null) || b=""
      if [[ ( $o == landable || $o == rejected ) && $b =~ ^[A-Za-z0-9_-]{1,80}$ ]]; then split_lookup "$i" "$b"; fi
      if [[ -z ${VERDICT[$i]} && $o == defer ]]; then split_defer "$i" "$row"; fi
    fi
    [[ -n ${VERDICT[$i]} ]] || keep_place "$i" "not decided by the checks on the rented runner: tried again"
  done
  log "land: $(for (( i = 0; i < N; i++ )); do [[ -n ${SPLIT_GONE[$i]:-} ]] && echo gone || echo "${VERDICT[$i]:-waits}"; done | sort | uniq -c | tr '\n' ' ')"
}
# split_lookup <index> <batch>: the checking server's job for the file, read by this job (signed GET
# /v1/batches/<batch>), as its verdict when it holds (split_gate); 1 when it decides nothing
split_lookup() {
  local i=$1 b=$2 f="$BC/lk.$2.json" out job sha want v ec reason err rc
  if [[ ! -s $f ]]; then
    out=$(timeout -k 2 40 "${LF[@]}" status "$b" 2> /dev/null) || out=""
    [[ $(jq -r '.status // 0' <<< "$out" 2> /dev/null) == 200 ]] || { log "${PATHS[$i]} (receipt ${SEQ[$i]}): the checking server did not give batch $b: not decided"; return 1; }
    printf '%s\n' "$out" > "$f" || return 1
  fi
  job=$(jq -c --arg id "s${SEQ[$i]}" '[.body.jobs[]? | select(.id == $id)] | if length == 1 then .[0] else empty end' "$f" 2> /dev/null) || job=""
  [[ -n $job ]] || { log "${PATHS[$i]} (receipt ${SEQ[$i]}): batch $b has no job for it: not decided"; return 1; }
  [[ $(jq -r '.path // "" | strings' <<< "$job") == "${PATHS[$i]}" && $(jq -r '.state // "" | strings' <<< "$job") == "done" ]] ||
    { log "${PATHS[$i]} (receipt ${SEQ[$i]}): batch $b's job for it is not at its path, or not done: not decided"; return 1; }
  jq -c '.result | objects' <<< "$job" > "$BC/v.$i.json" 2> /dev/null && [[ -s $BC/v.$i.json ]] || { log "${PATHS[$i]}: no result in batch $b: not decided"; return 1; }
  # (the bytes the server checked are the claim's: its content_sha256, none: not landable)
  want=$("${G[@]}" cat-file blob "${BLOB[$i]}" 2> /dev/null | sha256sum | cut -c1-64)
  sha=$(jq -r '.content_sha256 // "" | strings' "$BC/v.$i.json" 2> /dev/null) || sha=""
  if [[ ! $sha =~ ^[0-9a-f]{64}$ ]]; then log "${PATHS[$i]} (receipt ${SEQ[$i]}): the checking server's result names no content_sha256: not landable"; return 1; fi
  if [[ $sha != "$want" ]]; then log "${PATHS[$i]} (receipt ${SEQ[$i]}): the checking server checked other bytes than the claim's (content_sha256 $sha): not decided"; return 1; fi
  v=$(jq -r '.verdict // "" | strings' "$BC/v.$i.json"); ec=$(jq -r '.env_commit // "" | strings' "$BC/v.$i.json")
  [[ $v == accepted || $v == rejected ]] || { log "${PATHS[$i]} (receipt ${SEQ[$i]}): the checking server gave no verdict ($v): not decided"; return 1; }
  r_env_ok "$ec" "$START"; rc=$?
  (( rc == 0 )) || { log "${PATHS[$i]} (receipt ${SEQ[$i]}): the checking server's env_commit (${ec:-none}) is not a commit of main after the claim's ($rc): not decided"; return 1; }
  log "${PATHS[$i]} (receipt ${SEQ[$i]}): checking server (looked up, batch $b): $v (env ${ec:0:12})"
  if [[ $v == accepted ]]; then
    if [[ ${STATUS[$i]} != A ]]; then needs_hosted "$i" "it replaces a file on main (the checking server's accept lands only a new file)"; return 0; fi
    if ! r_pre_on_base "$i"; then keep_place "$i" "its prerequisite is a file of this claim, not on main yet: checked in a later claim"; return 0; fi
    if ! r_parity "$i"; then needs_hosted "$i" "the checking server's accept has no parity checks (or a proof's log mentions sorry)"; return 0; fi
    if ! r_pinned "$i"; then needs_hosted "$i" "the checking server's accept does not say its environment was pinned (env_pinned)"; return 0; fi
    VERDICT[$i]=accepted; REASON[$i]=""; ENVC[$i]=$ec; CHECKED[$i]=1; SPLIT_OK[$i]=1
    if [[ ${SLOW[$i]} =~ ^[1-9][0-9]*$ || ${RUNF[$i]} =~ ^[1-9][0-9]*$ ]] && r_ctx_rej "$i" "$ec"; then PASSED[$i]=1; fi
    return 0
  fi
  r_ctx_rej "$i" "$ec" || { log "${PATHS[$i]} (receipt ${SEQ[$i]}): rejected against prerequisites (or its own path) this claim did not mean: not decided"; return 1; }
  reason=$(jq -r '.reason // ""' "$BC/v.$i.json" | tr '\n' ' ' | sed 's/ *$//' | cut -c1-240)
  err=$(jq -r '.log // ""' "$BC/v.$i.json" | grep -m1 -E ':[0-9]+:[0-9]+: error' | cut -c1-200)
  VERDICT[$i]=rejected; CHECKED[$i]=1; REASON[$i]=$(printf '%s' "${reason:-Lean error}${err:+: $err}" | tr '\n' ' ' | cut -c1-300)
  return 0
}
# split_defer <index> <row>: the rented runner's deferral, bounded: its reason (printable, 300 characters), retryAt
# within a minute and a week, and only the flags that route or count (slow, runnerFault, slowPassed, needsLocal); never
# a keep (only a push this job made can earn one)
split_defer() {
  local i=$1 row=$2 r t now
  now=$(date +%s)
  r=$(jq -r '.reason // "" | strings | gsub("[^ -~]"; "") | .[:300]' <<< "$row" 2> /dev/null) || r=""
  [[ -n $r ]] || r="given back by the checks on the rented runner: tried again"
  t=$(jq -r '.retryAt // "" | strings' <<< "$row" 2> /dev/null) || t=""
  if [[ $t =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ ]] && t=$(date -u -d "$t" +%s 2> /dev/null) && [[ $t =~ ^[0-9]+$ ]]; then :
  else t=$(( now + 900 )); fi
  (( t >= now + 60 )) || t=$(( now + 60 )); (( t <= now + 7 * 86400 )) || t=$(( now + 7 * 86400 ))
  VERDICT[$i]=defer; REASON[$i]="rented runner: $r"; RETRY[$i]=$t
  jq -e '.slow == true' <<< "$row" > /dev/null 2>&1 && SLOWREP[$i]=1
  jq -e '.runnerFault == true' <<< "$row" > /dev/null 2>&1 && RUNREP[$i]=1
  jq -e '.slowPassed == true' <<< "$row" > /dev/null 2>&1 && PASSED[$i]=1
  jq -e '.needsLocal == true' <<< "$row" > /dev/null 2>&1 && NEEDLOC[$i]=1
  return 0
}
# split_diff_ok <main> <commit> <index>...: the landing commit, before its push: one parent, main as fetched; its diff
# against it exactly the given files, each gated (SPLIT_OK), at a LAND_RE path, added as a regular file with the claim's
# blob; nothing else
split_diff_ok() {
  local live=$1 c=$2 i want got par; shift 2
  (( $# )) || { log "the landing commit: no file"; return 1; }
  par=$("${G[@]}" rev-list --parents -n 1 "$c" 2> /dev/null) && [[ $par == "$c $live" ]] ||
    { log "the landing commit: its parents are not main as fetched ($par)"; return 1; }
  for i; do
    [[ ${SPLIT_OK[$i]:-} == 1 && ${VERDICT[$i]} == accepted && ${PATHS[$i]} =~ $LAND_RE && ${BLOB[$i]} =~ ^[0-9a-f]{40}$ ]] ||
      { log "the landing commit: ${PATHS[$i]} (receipt ${SEQ[$i]}) was not gated"; return 1; }
  done
  want=$(for i; do printf 'A 100644 %s %s\n' "${BLOB[$i]}" "${PATHS[$i]}"; done | sort)
  got=$("${G[@]}" diff-tree -r --no-renames --no-abbrev --no-commit-id "$live" "$c" 2> /dev/null |
    awk -F'\t' '{ split($1, a, " "); print a[5], a[2], a[4], $2 }' | sort) || got=""
  [[ -n $got && $got == "$want" ]] || { log "the landing commit's diff is not the gated files: $(head -c 300 <<< "$got")"; return 1; }
}

# split_renew (renew): the claim's lease while the work job runs
split_renew() {
  local every until next now ans held poll
  split_load
  every=${SITE_RENEW_SECONDS:-600}; [[ $every =~ ^[0-9]{1,6}$ ]] || every=600
  every=$(( 10#$every < 60 ? 60 : 10#$every > 1800 ? 1800 : 10#$every ))
  poll=${SITE_SPLIT_POLL_SECONDS:-15}; [[ $poll =~ ^[1-9][0-9]{0,3}$ ]] || poll=15
  until=${SITE_SPLIT_RENEW_UNTIL:-}; [[ $until =~ ^[0-9]{1,12}$ ]] || until=$(( SPLIT_AT + 3 * 3600 ))
  next=$(date +%s)
  while :; do
    now=$(date +%s)
    if (( now >= until )); then log "split renew: claim $CLAIM: the time bound is reached: stops"; return 0; fi
    if split_work_done; then log "split renew: claim $CLAIM: the work job has ended: stops (the land job renews from here)"; return 0; fi
    if (( now >= next )); then
      next=$(( now + every ))
      if ans=$(queue_api "$(jq -nc --arg c "$CLAIM" '{action: "renew", claim: $c}')"); then
        held=$(jq -r '.held[]? | numbers' <<< "$ans" 2> /dev/null) || held=""
        if [[ -z $held ]]; then log "split renew: claim $CLAIM holds nothing any more: stops"; return 0; fi
        log "split renew: claim $CLAIM renewed ($(wc -l <<< "$held") receipts held)"
      else log "split renew: claim $CLAIM: the renewal failed: again in ${every}s"; fi
    fi
    now=$(date +%s); (( next - now < poll )) && poll=$(( next - now < 1 ? 1 : next - now ))
    sleep "$poll"; poll=${SITE_SPLIT_POLL_SECONDS:-15}; [[ $poll =~ ^[1-9][0-9]{0,3}$ ]] || poll=15
  done
}
# split_work_done: 0 once the jobs API shows the work job (SITE_SPLIT_WORK_JOB, in run SITE_SPLIT_RUN_ID) completed
split_work_done() {
  local st j=${SITE_SPLIT_WORK_JOB:-} r=${SITE_SPLIT_RUN_ID:-}
  [[ $r =~ ^[0-9]{1,20}$ && $j =~ ^[A-Za-z0-9_-]{1,64}$ ]] || return 1
  st=$(timeout 30 gh api "repos/$REPO/actions/runs/$r/jobs?per_page=100" --jq ".jobs[] | select(.name == \"$j\") | .status" 2> /dev/null) || return 1
  [[ $st == completed ]]
}
