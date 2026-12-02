import Mathlib
/-! # An inequality involving the Mahler measure and the discriminant of a polynomial
https://mathoverflow.net/questions/242401 -/
namespace OMA.S_mo_242401
noncomputable def disc {n : ℕ} (l : ℂ) (r : Fin n → ℂ) : ℝ :=
  ‖l‖^(2*n-2) * ∏ i, ∏ j ∈ Finset.univ.filter (i < ·), ‖r i-r j‖^2
noncomputable def reduced {n : ℕ} (l : ℂ) (r : Fin n → ℂ) : ℝ :=
  sInf {v | ∃ a b c d : ℤ, (a*d-b*c=1 ∨ a*d-b*c= -1) ∧
    v = ‖l‖ * ∏ i, max ‖(a:ℂ)-r i*c‖ ‖(b:ℂ)-r i*d‖}
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ C p : ℝ, 0 < C ∧ 0 < p ∧
  ∀ (l : ℂ) (r : Fin n → ℂ), l ≠ 0 → disc l r ≠ 0 → C * (reduced l r)^p ≤ disc l r := by sorry
end OMA.S_mo_242401
