import OMAStatements.S_mo_187699

theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  refine ⟨hp.eq_one_or_self_of_dvd, ?_⟩
  intro a b
  constructor
  · intro h
    have hpos := hp.pos
    rcases b with _ | b
    · exact Or.inl ⟨by simpa using h, rfl⟩
    rcases b with _ | b
    · change a + p * 1 = p at h
      rw [Nat.mul_one] at h
      exact Or.inr ⟨by omega, rfl⟩
    · simp only [Nat.mul_succ] at h
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
