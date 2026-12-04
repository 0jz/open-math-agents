import OMAReductions.R_oeis_a133411_R1

-- Step oeis-a133411.R1.H1: hypothesis H1 of reduction oeis-a133411.R1
-- Both sequences start with 1 at index 1.

theorem OMA.solution : OMA.R_oeis_a133411_R1.H1 := by
  show OMA.S_oeis_a133411.b 1 = OMA.S_oeis_a133411.a 1
  simp [OMA.S_oeis_a133411.a, OMA.S_oeis_a133411.b]
