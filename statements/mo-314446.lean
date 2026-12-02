import Mathlib

namespace OMA.S_mo_314446

open CategoryTheory

/-- For any injective group homomorphism `i : Multiplicative (ZMod 3) →* Equiv.Perm (Fin 3)`
and any `k > 0`, the induced restriction map on group cohomology
`i^* : H^{4k}(S_3, ℤ) ⟶ H^{4k}(ℤ/3ℤ, ℤ)` is non-trivial. -/
theorem main :
    ∀ (i : Multiplicative (ZMod 3) →* Equiv.Perm (Fin 3)),
      Function.Injective i →
      ∀ k : ℕ, 0 < k →
        groupCohomology.map i
          (𝟙 (Rep.res i (Rep.trivial ℤ (Equiv.Perm (Fin 3)) ℤ))) (4 * k) ≠ 0 := by
  sorry

end OMA.S_mo_314446
