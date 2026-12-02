import OMAReductions.R_Oppermann_oppermann_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_R1_H2_R1.H1 := by
  intro h x hx
  obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
  obtain ⟨⟨d1, hd1_1, hd1_m, _, hp1⟩, ⟨d2, hd2_1, hd2_m, _, hp2⟩⟩ := h m (by omega)
  constructor
  · refine ⟨m * (m + 1) + d1, Finset.mem_Ioo.mpr ⟨?_, ?_⟩, hp1⟩
    · simp only [Nat.add_sub_cancel]
      nlinarith
    · nlinarith
  · refine ⟨(m + 1) ^ 2 + d2, Finset.mem_Ioo.mpr ⟨?_, ?_⟩, hp2⟩
    · omega
    · nlinarith
