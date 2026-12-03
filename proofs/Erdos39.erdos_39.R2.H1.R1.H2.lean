import OMAReductions.R_Erdos39_erdos_39_R2_H1_R1

-- Step Erdos39.erdos_39.R2.H1.R1.H2: hypothesis H2 of reduction Erdos39.erdos_39.R2.H1.R1
-- Credit: @AscentSB
-- H2 := ∀ r ≥ 1, ∃ J, ∀ j ≥ J, ((j + 2) ^ 2) ^ r ≤ 2 ^ j

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R2_H1_R1.H2 :=
  OMA.R_Erdos39_erdos_39_R2_H1_R1.envelope_subexponential

