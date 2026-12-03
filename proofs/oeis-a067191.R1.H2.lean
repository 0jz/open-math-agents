import OMAReductions.R_oeis_a067191_R1

-- Step oeis-a067191.R1.H2: hypothesis H2 of reduction oeis-a067191.R1
-- Credit: @AscentSB
-- H2 := ∀ n : ℕ,       (n = 48 ∨ n = 54 ∨ n = 64 ∨ n = 70 ∨ n = 74 ∨ n = 76 ∨ n = 82 ∨ n = 86 ∨ n = 94 ∨         n = 104 ∨ n = 124 ∨ n = 136 ∨ n = 148 ∨ n = 158 ∨ n = 164 ∨ n = 188) →     (_root_.OMA.S_oeis_a067191.goldbachReps n).card = 5  set_option maxRecDepth 1000000 in

theorem OMA.solution : OMA.R_oeis_a067191_R1.H2 :=
  OMA.R_oeis_a067191_R1.h2_true

