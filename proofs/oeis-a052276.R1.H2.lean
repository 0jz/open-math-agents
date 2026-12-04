import OMAReductions.R_oeis_a052276_R1

-- Step oeis-a052276.R1.H2: hypothesis H2 of reduction oeis-a052276.R1
-- The reduction file already proves this hypothesis as `classify_solutions`.

theorem OMA.solution : OMA.R_oeis_a052276_R1.H2 := by
  exact OMA.R_oeis_a052276_R1.classify_solutions
