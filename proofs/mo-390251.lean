import OMAStatements.S_mo_390251
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390251.main) := by
  intro h
  have hX : ¬ IsUnit (Polynomial.X : Polynomial ℚ) := Polynomial.not_isUnit_X
  have h1 := h (Polynomial.X ^ 2 - 1) ⟨Polynomial.X - 1, Polynomial.X + 1,
    Polynomial.not_isUnit_X_sub_C (1 : ℚ), by
      have := Polynomial.not_isUnit_X_sub_C (-1 : ℚ)
      simpa [sub_eq_add_neg] using this, by ring⟩
  have h2 : (Polynomial.X ^ 2 - 1 + 1 : Polynomial ℚ) = Polynomial.X * Polynomial.X := by ring
  rw [h2] at h1
  rcases h1.isUnit_or_isUnit rfl with h3 | h3 <;> exact hX h3

