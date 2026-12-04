import OMAReductions.R_oeis_a101183_R1

-- Step oeis-a101183.R1.H1: hypothesis H1 of reduction oeis-a101183.R1
-- For a single digit n one has f n = 2 n, so k = 1 works.

open OMA.S_oeis_a101183 in
theorem OMA.solution : OMA.R_oeis_a101183_R1.H1 := by
  intro n h1 h2
  refine ⟨1, Nat.one_pos, ?_⟩
  interval_cases n <;> norm_num [f]
