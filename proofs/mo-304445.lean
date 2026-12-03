import OMAStatements.S_mo_304445
import Mathlib

private lemma circle_deriv : deriv (fun s : ℂ => 2 * riemannZeta (2 * s)) 0 =
    2 * (deriv riemannZeta 0 * 2) := by
  have hi : HasDerivAt (fun s : ℂ => 2 * s) 2 0 := by
    simpa using (hasDerivAt_id (x := (0 : ℂ))).const_mul 2
  have hz : HasDerivAt riemannZeta (deriv riemannZeta 0) ((fun s : ℂ => 2*s) 0) := by
    simpa using (differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).hasDerivAt
  exact ((hz.comp (h := fun s : ℂ => 2*s) 0 hi).const_mul 2).deriv

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304445.main) := by
  intro h
  rw [circle_deriv, deriv_riemannZeta_zero] at h
  rw [show -(2 * (-Complex.log (2 * Real.pi) / 2 * 2)) =
        Complex.log (2 * Real.pi) + Complex.log (2 * Real.pi) by ring] at h
  have hn : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  rw [Complex.exp_add, Complex.exp_log hn] at h
  have hr : (2 * Real.pi) * (2 * Real.pi) = 2 * Real.pi := by exact_mod_cast h
  nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
