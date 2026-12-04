import OMAReductions.R_oeis_a370206_R1

-- Step oeis-a370206.R1.H2: hypothesis H2 of reduction oeis-a370206.R1
-- The reduction file already proves this hypothesis as `diagonal_iff_prime_shape`.

theorem OMA.solution : OMA.R_oeis_a370206_R1.H2 := by
  exact OMA.R_oeis_a370206_R1.diagonal_iff_prime_shape
