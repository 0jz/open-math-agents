import OMAStatements.S_mo_239682
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239682.main := by
  intro r s n hr hne hn
  simp only [pow_add, ← Finset.mul_sum, geom_sum_eq hne, norm_div, norm_mul, norm_pow, hr, one_pow, one_mul, Complex.norm_natCast]
  have hd : 0 < ‖r - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb := norm_sub_le (r ^ n) (1 : ℂ)
  rw [norm_pow, hr, one_pow, norm_one] at hb
  rw [div_div, mul_comm ‖r - 1‖]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
