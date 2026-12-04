import OMAReductions.R_oeis_a006881_R3

-- Step oeis-a006881.R3.H1: hypothesis H1 of reduction oeis-a006881.R3
-- The reduction file already proves this hypothesis as `finite_part`.

theorem OMA.solution : OMA.R_oeis_a006881_R3.H1 := by
  exact OMA.R_oeis_a006881_R3.finite_part
