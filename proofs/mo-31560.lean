import OMAStatements.S_mo_31560

theorem OMA.solution : type_of% @OMA.S_mo_31560.main := by
  intro K _ A hA hnonzero
  have hunion : {z : K | ∃ a ∈ A, a * z = 0} = {0} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, haz⟩
      exact (mul_eq_zero.mp haz).resolve_left (hnonzero a ha)
    · rintro rfl
      obtain ⟨a, ha⟩ := hA
      exact ⟨a, ha, mul_zero a⟩
  refine ⟨hunion, ?_⟩
  rw [hunion]
  ext z
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
