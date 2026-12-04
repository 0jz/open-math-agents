import OMAReductions.R_oeis_a064591_R1_H2_R1

-- Step oeis-a064591.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a064591.R1.H2.R1
-- The reduction file already proves this hypothesis as `one_prime_step`.

theorem OMA.solution : OMA.R_oeis_a064591_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a064591_R1_H2_R1.one_prime_step
