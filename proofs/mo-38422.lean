import OMAStatements.S_mo_38422
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_38422.main := by
  intro T _ a f g h x
  have key : ∀ (F : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) (m : ℤ),
      fourierCoeff (F : AddCircle T → ℂ) m
        = OMA.S_mo_38422.signal a F (((-m : ℤ) : ℝ) / T) := by
    intro F m
    rw [fourierCoeff_eq_intervalIntegral _ m a, OMA.S_mo_38422.signal, Complex.real_smul]
    congr 1
    · push_cast
      rw [one_div]
    · refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp only [smul_eq_mul, fourier_coe_apply]
      congr 1
      congr 1
      push_cast
      ring
  have hfg : f = g := by
    apply (fourierBasis (T := T)).repr.injective
    apply lp.ext
    funext m
    rw [fourierBasis_repr, fourierBasis_repr, key f m, key g m]
    exact h (-m)
  rw [hfg]
