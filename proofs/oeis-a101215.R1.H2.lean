import OMAReductions.R_oeis_a101215_R1

-- Step oeis-a101215.R1.H2: hypothesis H2 of reduction oeis-a101215.R1
-- The reduction file already proves this hypothesis as `dirichlet`.

theorem OMA.solution : OMA.R_oeis_a101215_R1.H2 := by
  exact OMA.R_oeis_a101215_R1.dirichlet
