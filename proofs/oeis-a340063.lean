import OMAStatements.S_oeis_a340063

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a340063.main) := by
  rintro ⟨a, ha, _, hrange⟩
  have h1 : (1 : ℕ) ∈ Set.range a := ⟨1, ha.2.2.1⟩
  rw [hrange] at h1
  exact lt_irrefl 1 h1
