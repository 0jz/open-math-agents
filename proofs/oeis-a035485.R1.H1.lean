import OMAReductions.R_oeis_a035485_R1

-- Step oeis-a035485.R1.H1: hypothesis H1 of reduction oeis-a035485.R1
-- The reduction file already proves this hypothesis as `h1_finite`.

theorem OMA.solution : OMA.R_oeis_a035485_R1.H1 := by
  exact OMA.R_oeis_a035485_R1.h1_finite
