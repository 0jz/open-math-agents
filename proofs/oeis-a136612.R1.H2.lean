import OMAReductions.R_oeis_a136612_R1

-- Step oeis-a136612.R1.H2: hypothesis H2 of reduction oeis-a136612.R1
-- The reduction file already proves this hypothesis as `polynomial_bound`.

theorem OMA.solution : OMA.R_oeis_a136612_R1.H2 := by
  exact OMA.R_oeis_a136612_R1.polynomial_bound
