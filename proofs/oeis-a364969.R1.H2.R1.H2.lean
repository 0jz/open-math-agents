import OMAReductions.R_oeis_a364969_R1_H2_R1

-- Step oeis-a364969.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a364969.R1.H2.R1
-- The reduction file already proves this hypothesis as `descent_step`.

theorem OMA.solution : OMA.R_oeis_a364969_R1_H2_R1.H2 := by
  exact OMA.R_oeis_a364969_R1_H2_R1.descent_step
