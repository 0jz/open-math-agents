import OMAReductions.R_oeis_a084746_R1

-- Step oeis-a084746.R1.H1: hypothesis H1 of reduction oeis-a084746.R1
-- Explicit witnesses k = 2, 1, 1, 2, 1, 2, 1, 2, 3 for n = 2, ..., 10.

theorem OMA.solution : OMA.R_oeis_a084746_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
