import OMAReductions.R_oeis_a362001_R1
import Mathlib

/-!
Step `oeis-a362001.R1.H1`.

A362001 on `k ∈ [328, 350]`: the decimal digits of `k ^ 2` form a subsequence of the decimal
digits of `2 ^ k` (at most 106 digits). `List.Sublist` is decidable, so each of the 23 cases is
evaluated literally by `decide`.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a362001_R1.H1 := by
  intro k hk
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  interval_cases k
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
