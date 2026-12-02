import OMAStatements.S_arxiv_1909_02546
import Mathlib

open MeasureTheory ProbabilityTheory Real
open OMA.S_arxiv_1909_02546

private lemma dtanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  rw [show Real.tanh = fun y => Real.sinh y / Real.cosh y by funext y; exact Real.tanh_eq_sinh_div_cosh y]
  apply ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv
  field_simp [(Real.cosh_pos x).ne'] <;> ring

private lemma mix (θ T : ℝ) (hθ : 0 < θ) (hT : 0 < T) :
    ∫ z, Real.exp (-(γf θ z T 0)) ∂(gaussianReal 0 (θ ^ 2 / T).toNNReal) =
        Real.sqrt (θ * T / Real.sinh (θ * T)) := by
  have hv : 0 < θ ^ 2 / T := by positivity
  let b : ℝ := Real.tanh (θ*T) / (2*θ^3)
  rw [integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.mpr hv).ne']
  simp only [smul_eq_mul, gaussianPDFReal, Real.coe_toNNReal _ hv.le, sub_zero]
  have he (z : ℝ) : (√(2 * π * (θ^2/T)))⁻¹ * exp (-z^2 / (2*(θ^2/T))) * exp (-γf θ z T 0) =
      ((√(2 * π * (θ^2/T)))⁻¹ * exp (-(log (cosh (θ*T))/2))) * exp (-b * z^2) := by
    simp only [mul_assoc, ← Real.exp_add]
    congr 2
    simp only [γf, b, sub_zero]
    field_simp [hθ.ne', hT.ne'] <;> ring
  simp_rw [he]
  rw [integral_const_mul, integral_gaussian, Real.exp_neg, Real.exp_half, Real.exp_log (Real.cosh_pos _)]
  rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  congr 1
  dsimp [b]
  rw [Real.tanh_eq_sinh_div_cosh]
  have hs : sinh (θ*T) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hθ hT)).ne'
  field_simp [hs, (Real.cosh_pos (θ*T)).ne', Real.pi_pos.ne', hθ.ne', hT.ne'] <;> ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_02546.main := by
  refine ⟨?_, mix⟩
  intro θ z T hθ
  have hd (t : ℝ) : HasDerivAt (fun s => θ*(T-s)) (-θ) t := by
    apply (((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul θ).congr_deriv
    ring
  have ht (t : ℝ) := (dtanh (θ*(T-t))).comp t (hd t)
  refine ⟨?_, ?_, ?_, by simp [Vf], by simp [bf], by simp [γf]⟩
  · intro t
    apply ((ht t).const_mul θ).congr_deriv
    unfold Vf
    ring
  · intro t
    apply ((ht t).const_mul (z/θ)).congr_deriv
    unfold Vf bf
    field_simp [hθ.ne'] <;> ring
  · intro t
    have hc := (Real.hasDerivAt_cosh (θ*(T-t))).comp t (hd t)
    have hl := hc.log (Real.cosh_pos _).ne'
    have hq := ((hd t).neg.add (ht t)).const_mul (z^2/θ^3)
    rw [show (fun s => 2 * γf θ z T s) = (fun s => log (cosh (θ*(T-s))) + z^2/θ^3 * (-(θ*(T-s)) + tanh (θ*(T-s)))) by funext s; unfold γf; ring]
    apply (hl.add hq).congr_deriv
    simp only [Function.comp_apply, bf, Vf, Real.tanh_eq_sinh_div_cosh]
    field_simp [hθ.ne', (Real.cosh_pos _).ne'] <;> ring
