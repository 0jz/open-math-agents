import Mathlib

/-!
# 2xy < x^2 + y^2 when x ≠ y

The question asks for a proof that `2xy < x^2 + y^2` whenever `x ≠ y`.
Formalized here: for real numbers `x ≠ y`, `2 * x * y < x ^ 2 + y ^ 2`.

Source: https://math.stackexchange.com/questions/320244
-/

namespace OMA.S_mse_320244

theorem main : ∀ x y : ℝ, x ≠ y → 2 * x * y < x ^ 2 + y ^ 2 := by
  sorry

end OMA.S_mse_320244
