import OMAReductions.R_oeis_a088249_R2

-- Step oeis-a088249.R2.H2: hypothesis H2 of reduction oeis-a088249.R2
-- The reduction file already proves this hypothesis as `finite_part`.

theorem OMA.solution : OMA.R_oeis_a088249_R2.H2 := by
  exact OMA.R_oeis_a088249_R2.finite_part
