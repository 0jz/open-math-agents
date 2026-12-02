import Mathlib

/-!
# n^3 + 2 is never divisible by 9

The question asks for a proof that `n^3 + 2` is not divisible by `9` for any integer `n`.
Formalized here: for every integer `n`, `9` does not divide `n ^ 3 + 2`.

Source: https://math.stackexchange.com/questions/1167968
-/

namespace OMA.S_mse_1167968

theorem main : ∀ n : ℤ, ¬ (9 : ℤ) ∣ n ^ 3 + 2 := by
  sorry

end OMA.S_mse_1167968
