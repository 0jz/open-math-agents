import OMAStatements.S_mo_272626

theorem OMA.solution : type_of% @OMA.S_mo_272626.main := by
  refine ⟨fun V _ H e => Set.ext fun v => Iff.rfl, ?_⟩
  refine ⟨{{0, 1}, {1, 2}, {0, 2}}, {{0, 1, 2}}, by decide, ?_⟩
  ext a b
  show (a ≠ b ∧ ∃ e ∈ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))), a ∈ e ∧ b ∈ e) ↔
    (a ≠ b ∧ ∃ e ∈ ({{0, 1, 2}} : Finset (Finset (Fin 3))), a ∈ e ∧ b ∈ e)
  revert a b
  decide
