import OMAReductions.R_oeis_a074482_R1
import Mathlib

/-!
Step `oeis-a074482.R1.H1`.

A074482 on `n ≤ 15`: an explicit `j < 400` is exhibited for which the recurrence value
`b n (j + 1)` has equal quotient and remainder on division by `j + 1 + n`. The sequence values
are computed literally by `decide` from the defining recursion.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a074482_R1.H1 := by
  intro n h15
  interval_cases n
  · exact ⟨396, by decide⟩
  · exact ⟨395, by decide⟩
  · exact ⟨394, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨10, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨24, by decide⟩
  · exact ⟨23, by decide⟩
  · exact ⟨28, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨25, by decide⟩
  · exact ⟨24, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨15, by decide⟩
