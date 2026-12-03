import OMAStatements.S_arxiv_2611_25844
import Mathlib

private lemma profile (r z : ℝ) (hr : r ≠ 0) :
    (∫ t in -r..r, Complex.exp ((z*t : ℝ)*Complex.I)) / (2*(r:ℂ)) = (Real.sinc (z*r) : ℂ) := by
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  by_cases hz : z = 0
  · subst z
    simp [intervalIntegral.integral_const, Complex.real_smul, two_mul, sub_neg_eq_add, hr']
  have hz' : (z:ℂ) ≠ 0 := by exact_mod_cast hz
  simp_rw [Complex.ofReal_mul, mul_right_comm (z:ℂ) _ Complex.I]
  rw [integral_exp_mul_complex (mul_ne_zero hz' Complex.I_ne_zero), Real.sinc_of_ne_zero (mul_ne_zero hz hr), Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_neg]
  rw [show (z:ℂ)*Complex.I*r = (z*r)*Complex.I by ring, show (z:ℂ)*Complex.I*(-r) = -(z*r)*Complex.I by ring, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844.main := by
  intro x z hx
  have hp := mul_pos (sub_pos.mpr hx.2) (show 0 < 1+x by linarith [hx.1])
  have hs := Real.sqrt_pos.2 (show 0 < 1-x^2 by nlinarith)
  simpa [OMA.S_arxiv_2611_25844.radius, div_eq_mul_inv] using profile (OMA.S_arxiv_2611_25844.radius x) z (by unfold OMA.S_arxiv_2611_25844.radius; positivity)
