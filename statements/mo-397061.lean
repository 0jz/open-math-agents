import Mathlib

/-!
# Rolle's theorem

The question names a Rolle property for self-maps of smooth varieties after the theorem it quotes
from elementary calculus: if `f(a) = f(b)` then there is a point `c` at which `f'(c) = 0`.
Formalized here: that theorem for a differentiable `f : ℝ → ℝ` and `a < b`, with `c` strictly
between `a` and `b`.

Source: https://mathoverflow.net/questions/397061
-/

namespace OMA.S_mo_397061

theorem main : ∀ f : ℝ → ℝ, Differentiable ℝ f → ∀ a b : ℝ, a < b → f a = f b →
    ∃ c ∈ Set.Ioo a b, deriv f c = 0 := by
  sorry

end OMA.S_mo_397061
