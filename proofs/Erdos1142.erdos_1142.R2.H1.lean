import OMAReductions.R_Erdos1142_erdos_1142_R2

-- Step Erdos1142.erdos_1142.R2.H1: hypothesis H1 of reduction Erdos1142.erdos_1142.R2
-- The reduction file already proves this hypothesis as `finite_sieve_unbounded`.

theorem OMA.solution : OMA.R_Erdos1142_erdos_1142_R2.H1 := by
  exact OMA.R_Erdos1142_erdos_1142_R2.finite_sieve_unbounded
