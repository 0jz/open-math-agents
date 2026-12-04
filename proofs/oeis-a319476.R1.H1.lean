import OMAReductions.R_oeis_a319476_R1
import Mathlib

/-!
Step `oeis-a319476.R1.H1`.
A319476 (Kagey): the minimum number `a m` of distinct distances determined by `m` non-attacking
rooks on an `m × m` board equals `b (n - 1) - 1`, where `b` counts the values of `i ^ 2 + j ^ 2`
with `i, j ≤ m`. For `n = 1` the single placement of one rook has no pairs, so `a 1 = 0 = b 0 - 1`;
for `n = 2` the minimum over the `4! = 24` placements of `Fin 4` is `2 = b 1 - 1`. Both are
finite computations over `Finset.univ` images, closed by `decide`.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a319476_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · decide
  · decide
