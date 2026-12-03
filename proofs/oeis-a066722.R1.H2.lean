import OMAReductions.R_oeis_a066722_R1

-- Step oeis-a066722.R1.H2: hypothesis H2 of reduction oeis-a066722.R1
-- Credit: @AscentSB
-- H2 := ∀ n : ℕ,       (n = 60 ∨ n = 66 ∨ n = 72 ∨ n = 100 ∨ n = 106 ∨ n = 110 ∨ n = 116 ∨ n = 118 ∨ n = 134 ∨         n = 146 ∨ n = 166 ∨ n = 172 ∨ n = 182 ∨ n = 212 ∨ n = 248 ∨ n = 332) →     (_root_.OMA.S_oeis_a066722.goldbachReps n).card = 6  set_option maxRecDepth 1000000 in

theorem OMA.solution : OMA.R_oeis_a066722_R1.H2 :=
  OMA.R_oeis_a066722_R1.h2_true

