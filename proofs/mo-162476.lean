import OMAStatements.S_mo_162476

open OMA.S_mo_162476

theorem OMA.solution : type_of% @OMA.S_mo_162476.main := by
  change Function.Injective lineSum ∧ Finset.univ.image lineSum = Finset.Icc (0 : ℤ) 11
  constructor
  · change ∀ a b : Fin 3 × Fin 2 × Fin 2, lineSum a = lineSum b → a = b
    decide
  · decide
