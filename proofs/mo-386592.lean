import OMAStatements.S_mo_386592

theorem OMA.solution : type_of% @OMA.S_mo_386592.main := by
  intro a b hind
  have hrange : Set.range (![a, b] : Fin 2 → MvPolynomial (Fin 2) ℂ) = {a, b} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have e := hind.aevalEquiv.symm
  rw [hrange] at e
  exact ⟨e⟩
