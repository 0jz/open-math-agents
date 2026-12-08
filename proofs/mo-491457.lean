import OMAStatements.S_mo_491457

open OMA.S_mo_491457

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491457.main) := by
  intro h
  obtain ⟨z, hz, hu⟩ := h 5 (by decide) (by decide)
  let a : GaussianInt := ⟨-1, 2⟩
  let b : GaussianInt := ⟨-1, -2⟩
  have ha : a.norm = (5 : ℕ) ∧
      (2 * (1 + Zsqrtd.sqrtd) : GaussianInt) ∣ a - 1 := by
    constructor
    · decide
    · exact ⟨⟨0, 1⟩, by decide⟩
  have hb : b.norm = (5 : ℕ) ∧
      (2 * (1 + Zsqrtd.sqrtd) : GaussianInt) ∣ b - 1 := by
    constructor
    · decide
    · exact ⟨⟨-1, 0⟩, by decide⟩
  have hab : a = b := (hu a ha).trans (hu b hb).symm
  exact (by decide : a ≠ b) hab
