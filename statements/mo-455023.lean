import Mathlib

namespace OMA.S_mo_455023

open MeasureTheory
open scoped FourierTransform ComplexConjugate

/-!
MathOverflow #455023:
Let `F : [0, ∞) → [0, ∞)` be increasing, `C^1` and `L`-Lipschitz with `F 0 = 0`.
Let `u ∈ L^1(ℝ^d)` with `u ≥ 0` such that `F ∘ u ∈ L^1(ℝ^d)`.
Does `Re (conj (𝓕 u ξ) * 𝓕 (F ∘ u) ξ) ≥ 0` hold for all `ξ ∈ ℝ^d`?
-/

theorem main :
    ∀ (d : ℕ) (_ : 0 < d)
      (F : ℝ → ℝ)
      (_ : ∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ F y)
      (_ : MonotoneOn F (Set.Ici 0))
      (_ : ContDiffOn ℝ 1 F (Set.Ici 0))
      (L : NNReal) (_ : LipschitzOnWith L F (Set.Ici 0))
      (_ : F 0 = 0)
      (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (_ : Integrable u)
      (_ : ∀ x, 0 ≤ u x)
      (_ : Integrable (fun x => F (u x)))
      (ξ : EuclideanSpace ℝ (Fin d)),
      0 ≤ ((conj (𝓕 (fun x => (u x : ℂ)) ξ)) * 𝓕 (fun x => (F (u x) : ℂ)) ξ).re := by
  sorry

end OMA.S_mo_455023
