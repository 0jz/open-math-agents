import Mathlib
/-! Extrinsic horizontal path lifting — https://mathoverflow.net/questions/359553 -/
namespace OMA.S_mo_359553
abbrev I := Set.Icc (0 : ℝ) 1

theorem main : ∀ w : Fin 2 → ℝ → ℝ, (∀ i, ContDiffOn ℝ ⊤ (w i) I) →
    ∃ γ : Fin 3 → ℝ → ℝ, (∀ i, ContDiff ℝ 1 (γ i)) ∧ ∀ t ∈ I,
      (∑ i, γ i t ^ 2) = 1 ∧
      (∑ i, deriv (γ i) t ^ 2) = ∑ i, derivWithin (w i) I t ^ 2 := by sorry
end OMA.S_mo_359553
