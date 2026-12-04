import OMAReductions.R_oeis_a355374_R1

-- Step oeis-a355374.R1.H1: hypothesis H1 of reduction oeis-a355374.R1
-- The reduction file already proves this hypothesis as `prime_count_estimate`.

theorem OMA.solution : OMA.R_oeis_a355374_R1.H1 := by
  exact OMA.R_oeis_a355374_R1.prime_count_estimate
