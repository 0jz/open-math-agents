#!/usr/bin/env bash
# A review that keeps failing before a decision backs off (tools/merger_turn.py recover): the first
# MERGER_RETRY_FREE retries (3) come back after 120 s as before, then the wait doubles up to MERGER_RETRY_MAX. It is
# never dropped. Batch rows waiting for their verdict file are not failures. The count goes with the row.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d); trap 'rm -rf "$ROOT"' EXIT
rows="$ROOT/review-rows"; mkdir -p "$rows" "$ROOT/spool" "$ROOT/done"
head=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
printf '%s\t%s\t1\tlink\twhen\tsuccess\tcheck-proof #77\n' 177 "$head" > "$rows/177.1"
printf '%s\t%s\t1\tlink\twhen\tsuccess\tbatch #12\tbatch\n' "b12-${head:0:12}" "$head" > "$rows/b12-${head:0:12}.1"
t=1800000000
recover_at() {  # $1: seconds since the row's last attempt; prints how many rows went back
  rm -f "$ROOT"/spool/c.*
  touch -d "@$t" "$rows/177.1" "$rows/b12-${head:0:12}.1"
  python3 -I "$root/tools/merger_turn.py" recover "$ROOT" "$((t + $1))"
  grep -h 'check-proof #77' "$ROOT"/spool/c.* 2>/dev/null | wc -l
}
fails() { cat "$rows/.fails/177.1" 2>/dev/null || echo 0; }
# Retries 1-3 keep the usual 120 s.
for n in 1 2 3; do
  [[ $(recover_at 119) == 0 && $(fails) == $((n - 1)) ]]
  [[ $(recover_at 120) == 1 && $(fails) == "$n" ]]
done
# Then 240, 480, 960, ... seconds.
for wait in 240 480 960 1920; do
  [[ $(recover_at $((wait - 1))) == 0 ]]
  [[ $(recover_at "$wait") == 1 ]]
done
[[ $(fails) == 7 ]]
# Capped at MERGER_RETRY_MAX (default 3600), never dropped.
[[ $(recover_at 3599) == 0 ]]
[[ $(recover_at 3600) == 1 ]]
echo 30 > "$rows/.fails/177.1"
[[ $(recover_at 3600) == 1 ]]
[[ $(MERGER_RETRY_MAX=600 recover_at 600) == 1 ]]
# MERGER_RETRY_FREE=100 turns the back-off off for counts below it.
echo 9 > "$rows/.fails/177.1"
[[ $(MERGER_RETRY_FREE=100 recover_at 120) == 1 ]]
# Batch rows waiting for a verdict file keep 120 s and get no count.
[[ ! -e "$rows/.fails/b12-${head:0:12}.1" ]]
# A garbled count is read as 0.
echo junk > "$rows/.fails/177.1"
[[ $(recover_at 120) == 1 && $(fails) == 1 ]]
# The count goes when the row goes.
rm "$rows/177.1"
python3 -I "$root/tools/merger_turn.py" recover "$ROOT" "$t"
[[ ! -e "$rows/.fails/177.1" ]]
# The settled worker also removes it (tools/merger_order.sh finish_ordered_review).
grep -q '"$ORDER_ROWS/.fails/${ORDER_ROW##\*/}"' "$root/tools/merger_order.sh"
echo "test_merger_retry_backoff: ok"
