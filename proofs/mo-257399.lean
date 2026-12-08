import OMAStatements.S_mo_257399
import Mathlib

-- Credit: @Oceanswave

/-!
Disproof of `mo-257399`: for all `a, b : ℂ`, `|Complex.arg (b / a)| ≤ Real.pi`, so
`e a b = |Complex.arg (b / a)| / (2 * Real.pi) ≤ 1 / 2`. Since `Real.pi > 3`, we have
`3 * Real.pi / 4 > 1 / 2`, refuting the claimed equality `e (exp (π / 4 * I)) (-I) = 3 * π / 4`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257399.main) := by
  intro h
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith
  have hle : ∀ a b : ℂ, OMA.S_mo_257399.e a b ≤ 1 / 2 := fun a b => by
    rw [OMA.S_mo_257399.e, div_le_iff₀ h2pi]
    linarith [Complex.abs_arg_le_pi (b / a)]
  have h1 : 3 * Real.pi / 4 ≤ 1 / 2 := le_trans h.symm.le (hle _ _)
  linarith
