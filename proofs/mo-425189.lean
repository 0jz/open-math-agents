import OMAStatements.S_mo_425189
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_425189.main := by
  intro n hn t
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have htrig : Real.cos ((n : ℝ)^2 * t)^2 + Real.sin ((n : ℝ)^2 * t)^2 = 1 := by
    simpa using Real.cos_sq_add_sin_sq ((n : ℝ)^2 * t)
  field_simp
  nlinarith
