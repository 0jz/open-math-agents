import OMAReductions.R_oeis_a144247_R1_H1_R1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 40000 in
theorem OMA.solution : OMA.R_oeis_a144247_R1_H1_R1.H1 := by
  intro k hk0 hk1 hodd _ _
  interval_cases k <;> first | (exfalso; cases hodd; omega) | decide
