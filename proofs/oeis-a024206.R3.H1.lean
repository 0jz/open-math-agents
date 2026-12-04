import OMAReductions.R_oeis_a024206_R3

-- Step oeis-a024206.R3.H1: hypothesis H1 of reduction oeis-a024206.R3
-- The reduction file already proves this hypothesis as `finite_check`.

theorem OMA.solution : OMA.R_oeis_a024206_R3.H1 := by
  exact OMA.R_oeis_a024206_R3.finite_check
