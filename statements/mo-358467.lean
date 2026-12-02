import Mathlib
/-! # Existence of a maximal rank CR Lie subalgebra
https://mathoverflow.net/questions/358467

Use the conjugation real-form model. The right side is a quadratic test on a covector: by bilinearity it suffices to evaluate the identity on basis pairs.
-/
namespace OMA.S_mo_358467
open Module
theorem main : ∀ (n : ℕ) (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (c : L ≃ₛₗ[starRingEnd ℂ] L) (_ : ∀ x, c (c x) = x) (_ : ∀ x y, c ⁅x,y⁆ = ⁅c x,c y⁆)
    (H : LieSubalgebra ℂ L), finrank ℂ L = 2*n+1 → finrank ℂ H = n+1 →
    H.toSubmodule ⊔ H.toSubmodule.map c.toLinearMap = ⊤ →
    ((∃ K : LieSubalgebra ℂ L, K ≤ H ∧ finrank ℂ K = n ∧ Disjoint K.toSubmodule (K.toSubmodule.map c.toLinearMap)) ↔
    ∃ (u : H) (f : H →ₗ[ℂ] ℂ), (u : L) ∈ H.toSubmodule.map c.toLinearMap ∧ f u ≠ 0 ∧
      ∀ x y : H, f u * f ⁅x,y⁆ = f x * f ⁅u,y⁆ + f y * f ⁅x,u⁆) := by sorry
end OMA.S_mo_358467
