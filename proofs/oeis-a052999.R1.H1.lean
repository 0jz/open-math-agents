import OMAReductions.R_oeis_a052999_R1

-- Step oeis-a052999.R1.H1: hypothesis H1 of reduction oeis-a052999.R1
-- The reduction file already proves this hypothesis as `finite_part`.

theorem OMA.solution : OMA.R_oeis_a052999_R1.H1 := by
  exact OMA.R_oeis_a052999_R1.finite_part
