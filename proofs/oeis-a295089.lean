import OMAStatements.S_oeis_a295089

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a295089.main) := by
  intro h
  have h2 := h 2 (by omega)
  exact absurd h2 (by decide)
