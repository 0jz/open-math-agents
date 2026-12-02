import Mathlib

/-!
# Liouville's theorem for bounded entire functions

The question asks whether the modulus of an entire function can decay in every direction except
the positive real axis, and names Liouville's theorem as one constraint it checked. Formalized here:
Liouville's theorem: an entire function `ℂ → ℂ` with bounded range is constant.

Source: https://mathoverflow.net/questions/368693
-/

namespace OMA.S_mo_368693

theorem main : ∀ f : ℂ → ℂ, Differentiable ℂ f → Bornology.IsBounded (Set.range f) →
    ∀ z w : ℂ, f z = f w := by
  sorry

end OMA.S_mo_368693
