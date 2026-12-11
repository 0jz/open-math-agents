#!/usr/bin/env bash
# tools/verdict_one.sh main_mirror: one copy of main per runner. One attempt at a time goes to GitHub; slots that waited
# for it share its result (good or failed); a fresh enough result needs no attempt; a recent failure sends callers
# straight to their own GitHub fetch; a new mirror starts from the slot's copy (hard links); 0 turns it off.
# 11 Dec: ~50 slots fetched main from GitHub at once after every push ("gitmon refuses to schedule us").
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
src="$T/origin"; git init -q -b main "$src"; echo a > "$src/a"; git -C "$src" add a; git -C "$src" commit -qm one
export GITHUB_WORKSPACE="$T/ws"; mkdir -p "$GITHUB_WORKSPACE"; M="$GITHUB_WORKSPACE/main-mirror.git"
slot() { git clone -q --depth 1 "file://$src" "$T/$1/base"; }
commit() { echo "$1" > "$src/$1"; git -C "$src" add "$1"; git -C "$src" commit -qm "$1"; git -C "$src" rev-parse HEAD; }
age_out() { printf '%s %s ok %s\n' $(( $(date +%s) - 100 )) $(( $(date +%s) - 99 )) "$(git -C "$M" rev-parse refs/mirror/main)" > "$M.result"; }
source <(sed -n '/^MIRROR_RESULT=/p; /^main_mirror_read() {/,/^}/p; /^main_mirror_ok() {/,/^}/p; /^main_mirror_failed() {/,/^}/p;
  /^main_mirror_seed() {/,/^}/p; /^main_mirror() {/,/^}/p; /^main_from_mirror() {/,/^}/p' "$repo/tools/verdict_one.sh")
# count attempts to fetch main from GitHub (here: the origin repository) into the mirror; FETCH_SLEEP slows them
mkdir -p "$T/bin"; real=$(command -v git)
cat > "$T/bin/git" <<EOF
#!/bin/bash
for a; do [[ \$a == --git-dir=*main-mirror.git ]] && { echo x >> "$T/fetches"; sleep "\${FETCH_SLEEP:-0}";
  $real "\$@"; rc=\$?; sleep "\${FETCH_SLEEP_AFTER:-0}"; exit \$rc; }; done
exec $real "\$@"
EOF
chmod +x "$T/bin/git"; PATH="$T/bin:$PATH"; : > "$T/fetches"; n() { wc -l < "$T/fetches"; }
slot w1; slot w2; one=$(git -C "$src" rev-parse HEAD)

# 1: the first read seeds the mirror from the slot's copy (hard links), fetches once, and serves main locally
[[ $(cd "$T/w1" && main_from_mirror refs/oma/review/main) == "$one" && $(n) == 1 ]]
[[ $(git -C "$T/w1/base" rev-parse refs/oma/review/main) == "$one" ]]
pack=$(ls "$T/w1/base/.git/objects/pack/"*.pack | head -1)
[[ $(stat -c %i "$pack") == $(stat -c %i "$M/objects/pack/${pack##*/}") ]]
# no remote-tracking ref, no reflog, no auto gc
[[ -z $(git -C "$M" for-each-ref refs/remotes) && ! -d $M/logs/refs/remotes ]]
# 2: within the age no slot goes to GitHub again, even with GitHub gone
mv "$src" "$T/gone"
[[ $(cd "$T/w2" && main_from_mirror refs/oma/review/main) == "$one" && $(n) == 1 ]]
mv "$T/gone" "$src"
# 3: an old result is fetched again and the new main is served
two=$(commit two); age_out
[[ $(cd "$T/w1" && main_from_mirror refs/oma/lint/main) == "$two" && $(n) == 2 ]]
# 4: many slots at once after main moved, with a fetch slower than the age: one attempt, every slot gets the new main
three=$(commit three); age_out
for i in 3 4 5 6 7 8; do slot "w$i"; done
for i in 1 2 3 4 5 6 7 8; do ( cd "$T/w$i" && FETCH_SLEEP=3 MERGER_MAIN_MIRROR_AGE=1 main_from_mirror refs/oma/review/main > "$T/out$i" ) & done; wait
for i in 1 2 3 4 5 6 7 8; do [[ $(cat "$T/out$i") == "$three" ]]; done
[[ $(n) == 3 ]]
# 5: lint asks for main as of an advertised time: a fetch started after it serves it (even when main moved on since);
# one started before it does not
t_adv=$(date +%s); sleep 1; four=$(commit four); age_out
[[ $(cd "$T/w1" && main_from_mirror refs/oma/lint/main "$t_adv") == "$four" && $(n) == 4 ]]
commit five > /dev/null
[[ $(cd "$T/w2" && main_from_mirror refs/oma/lint/main "$t_adv") == "$four" && $(n) == 4 ]]
[[ $(cd "$T/w2" && main_from_mirror refs/oma/lint/main $(( $(date +%s) + 1 ))) != "$four" && $(n) == 5 ]]
# 5b: a wanted commit the mirror holds is served without a fetch whatever the times; one it lacks is fetched
cur=$(git -C "$M" rev-parse refs/mirror/main); c=$(n)
[[ $(cd "$T/w1" && main_from_mirror refs/oma/lint/main $(( $(date +%s) + 9 )) "$cur") == "$cur" && $(n) == "$c" ]]
six=$(commit six)
[[ $(cd "$T/w1" && main_from_mirror refs/oma/lint/main $(( $(date +%s) + 9 )) "$six") == "$six" && $(n) == $(( c + 1 )) ]]
! ( cd "$T/w1" && main_from_mirror refs/oma/lint/main "$(date +%s)" "not-a-sha" >/dev/null )
# 5c: a lint caller that waited for a fetch started before its advertised main never gets that older main
age_out; c=$(n); c1=$(git -C "$src" rev-parse HEAD)
( cd "$T/w3" && FETCH_SLEEP_AFTER=3 main_from_mirror refs/oma/review/main > "$T/slow" ) & sleep 1
c2=$(commit seven); t_adv=$(date +%s)
[[ $(cd "$T/w4" && main_from_mirror refs/oma/lint/main $(( t_adv + 1 )) "$c2") == "$c2" ]]; wait
[[ $(cat "$T/slow") == "$c1" && $(n) == $(( c + 2 )) ]]
# 6: off (0) or bad values: no mirror
for bad in 0 abc 1234; do ! ( cd "$T/w1" && MERGER_MAIN_MIRROR_AGE=$bad main_mirror "$(date +%s)" >/dev/null ); done
! ( cd "$T/w1" && main_mirror "soon" >/dev/null ); ! ( cd "$T/w1" && GITHUB_WORKSPACE= main_mirror "$(date +%s)" >/dev/null )
# 7: GitHub failing: one attempt for all waiting slots, then every caller falls back at once during the cooldown
age_out; keep=$(git -C "$M" rev-parse refs/mirror/main); mv "$src" "$T/gone"; c=$(n)
for i in 1 2 3 4; do ( cd "$T/w$i" && ! FETCH_SLEEP=2 main_from_mirror refs/oma/review/main > /dev/null 2>&1 ) & done; wait
[[ $(n) == $(( c + 1 )) ]]
! ( cd "$T/w5" && main_from_mirror refs/oma/review/main >/dev/null 2>&1 ); [[ $(n) == $(( c + 1 )) ]]
[[ $(git -C "$M" rev-parse refs/mirror/main) == "$keep" ]]
# after the cooldown a new attempt is made (and succeeds once GitHub is back)
mv "$T/gone" "$src"
printf '%s %s fail -\n' $(( $(date +%s) - 101 )) $(( $(date +%s) - 100 )) > "$M.result"   # the failure is old now
[[ -n $(cd "$T/w5" && main_from_mirror refs/oma/review/main) && $(n) == $(( c + 2 )) ]]
# 8: a lock file a killed fetch left behind (older than 2 minutes) does not wedge the mirror
age_out; touch -d '-5 minutes' "$M/shallow.lock"
[[ -n $(cd "$T/w1" && main_from_mirror refs/oma/review/main) && ! -e $M/shallow.lock ]]
# 9: a seed left half way is cleared; a seed that cannot be made leaves no (empty) mirror: the caller falls back
rm -rf "$M" "$M.result"; mkdir -p "$M.new/junk"
[[ -n $(cd "$T/w1" && main_from_mirror refs/oma/review/main) && -d $M && ! -e $M.new ]]
rm -rf "$M" "$M.result"; mkdir -p "$T/nobase/base"
! ( cd "$T/nobase" && main_from_mirror refs/oma/review/main >/dev/null 2>&1 ); [[ ! -e $M ]]
echo "main mirror: single attempt shared by waiters, slow fetches, advertised-time reads, cooldown, seed and locks passed."
