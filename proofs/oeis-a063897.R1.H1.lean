import OMAReductions.R_oeis_a063897_R1

-- Step oeis-a063897.R1.H1: hypothesis H1 of reduction oeis-a063897.R1
-- The single witness k = 65704 works for all j up to 4 (65701, 65699, 65687, 65447, 167 are prime).

open OMA.S_oeis_a063897 in
theorem OMA.solution : OMA.R_oeis_a063897_R1.H1 := by
  intro n hn
  refine ⟨65704, fun j hj => ?_⟩
  have : j ≤ 4 := le_trans hj hn
  interval_cases j <;> norm_num [F]
