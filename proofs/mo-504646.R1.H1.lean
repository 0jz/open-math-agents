import OMAReductions.R_mo_504646_R1

-- Step mo-504646.R1.H1: hypothesis H1 of reduction mo-504646.R1
-- Credit: @AscentSB
-- H1 := ∀ (m n : ℕ) (word : Fin m → Fin n),       ∃ color : Fin n → Fin 4, ∀ i j : Fin m,         i.val + 1 = j.val → word i ≠ word j →         ((∀ k : Fin m, k < j → word k ≠ word j) ∨           (∀ k : Fin m, i < k → word k ≠ word i)) →         color (word i) ≠ color (word j)

theorem OMA.solution : OMA.R_mo_504646_R1.H1 :=
  OMA.R_mo_504646_R1.boundary_color

