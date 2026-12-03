import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1.H1 := by
  intro h V G hlt
  obtain hd | ⟨d, hd⟩ : G.emaxDegree = ⊤ ∨ ∃ d : ℕ, G.emaxDegree = d := by
    by_cases ht : G.emaxDegree = ⊤
    · exact Or.inl ht
    · exact Or.inr ((ENat.ne_top_iff_exists.mp ht).imp fun d hd => hd.symm)
  · rw [hd, add_top, top_add]; exact le_top
  obtain ⟨w, hw⟩ : ∃ w : ℕ, G.ecliqueNum = w :=
    (ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)).imp fun w hw => hw.symm
  rw [hw, hd] at hlt ⊢
  have hlt' : w < d := by exact_mod_cast hlt
  have hc := (h G w d hw hd hlt').chromaticNumber_le
  calc 2 * G.chromaticNumber ≤ 2 * (((w + d + 2) / 2 : ℕ) : ℕ∞) := by gcongr
    _ = ((2 * ((w + d + 2) / 2) : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((w + d + 2 : ℕ) : ℕ∞) := Nat.cast_le.mpr (Nat.mul_div_le _ _)
    _ = (w : ℕ∞) + (d : ℕ∞) + 2 := by push_cast; rfl
