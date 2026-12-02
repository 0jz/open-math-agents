import OMAStatements.S_mo_226832

theorem OMA.solution : type_of% @OMA.S_mo_226832.main := by
  intro a b c ha hb hc hab hca
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  obtain ⟨c', rfl⟩ := hc
  rcases Nat.lt_or_ge (2 * b' + 1 - (c' + c') - 1) (2 * a' + 1 - 2 * (c' + c')) with hlt | hge
  · rw [Nat.choose_eq_zero_of_lt hlt]
    exact ⟨0, rfl⟩
  obtain ⟨r, hr, hr1⟩ : ∃ r, 2 * b' + 1 - (c' + c') - 1 = 2 * r ∧ 1 ≤ r :=
    ⟨b' - c', by omega, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, 2 * a' + 1 - 2 * (c' + c') = 2 * t + 1 := ⟨a' - 2 * c', by omega⟩
  rw [hr, ht]
  have key := Nat.add_one_mul_choose_eq (2 * r - 1) (2 * t)
  rw [show 2 * r - 1 + 1 = 2 * r by omega] at key
  have hev : Even ((2 * r).choose (2 * t + 1) * (2 * t + 1)) := by
    rw [← key]
    exact Nat.even_mul.mpr (Or.inl ⟨r, by omega⟩)
  rcases Nat.even_mul.mp hev with h | h
  · exact even_iff_two_dvd.mp h
  · exfalso
    obtain ⟨w, hw⟩ := h
    omega
