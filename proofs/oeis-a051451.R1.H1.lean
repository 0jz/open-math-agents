import OMAReductions.R_oeis_a051451_R1

-- Step oeis-a051451.R1.H1: hypothesis H1 of reduction oeis-a051451.R1
-- The reduction file already proves this hypothesis as `finite_part`.

theorem OMA.solution : OMA.R_oeis_a051451_R1.H1 := by
  exact OMA.R_oeis_a051451_R1.finite_part
