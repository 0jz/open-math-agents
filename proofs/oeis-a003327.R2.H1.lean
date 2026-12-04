import OMAReductions.R_oeis_a003327_R2

-- Step oeis-a003327.R2.H1: hypothesis H1 of reduction oeis-a003327.R2
-- The reduction file already proves this hypothesis as `finite_window`.

theorem OMA.solution : OMA.R_oeis_a003327_R2.H1 := by
  exact OMA.R_oeis_a003327_R2.finite_window
