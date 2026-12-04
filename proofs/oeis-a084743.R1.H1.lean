import OMAReductions.R_oeis_a084743_R1
import Mathlib

-- Step oeis-a084743.R1.H1: explicit witnesses k = 1, 1, 2, 1 for n = 1, 2, 3, 4.

theorem OMA.solution : OMA.R_oeis_a084743_R1.H1 := by
  intro n h1 h4
  interval_cases n
  · exact ⟨1, le_rfl, by norm_num⟩
  · exact ⟨1, le_rfl, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, le_rfl, by norm_num⟩
