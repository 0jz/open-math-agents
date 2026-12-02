import OMAStatements.S_mo_191385

theorem OMA.solution : type_of% @OMA.S_mo_191385.main := by
  intro α inst D
  unfold OMA.S_mo_191385.JoinDense
  constructor
  · intro h x
    obtain ⟨S, hSD, hS⟩ := h x
    refine ⟨?_, ?_⟩
    · intro d hd
      exact hd.2
    · intro y hy
      apply hS.2
      intro d hd
      exact hy (show d ∈ {a : α | a ∈ D ∧ a ≤ x} from ⟨hSD hd, hS.1 hd⟩)
  · intro h x
    exact ⟨{d : α | d ∈ D ∧ d ≤ x}, fun _ hd => hd.1, h x⟩
