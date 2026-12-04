import OMAReductions.R_oeis_a400690_R1

-- Step oeis-a400690.R1.H2: hypothesis H2 of reduction oeis-a400690.R1
-- The reduction file already proves this hypothesis as `boundary_strips`.

theorem OMA.solution : OMA.R_oeis_a400690_R1.H2 := by
  exact OMA.R_oeis_a400690_R1.boundary_strips
