import OMAStatements.S_arxiv_2002_01790
import Mathlib
open MeasureTheory ProbabilityTheory Real

private lemma coord {ι : Type} [Fintype ι] (i : ι) : (∫ g, |g i| ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) = ∫ x, |x| ∂gaussianReal 0 1 := by
  exact integral_comp_eval (X := fun _ : ι => ℝ) (μ := fun _ => gaussianReal 0 1) (i := i) (f := fun x : ℝ => |x|) (by fun_prop)

private lemma moment : (∫ x, |x| ∂gaussianReal 0 1) = (√(π / 2))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul] <;> try exact one_ne_zero
  simp [gaussianPDFReal] <;> try norm_num
  have A := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.Gamma_one] at A
  have B := @integral_comp_abs (fun x => x * exp (-(1/2) * x^2))
  simp only [sq_abs] at B
  simp only [← neg_mul] at A
  rw [A] at B
  calc
    _ = (√π)⁻¹ * (√2)⁻¹ * (∫ x : ℝ, |x| * exp (-(1/2) * x^2)) := by rw [← integral_const_mul]; congr 1; funext x; ring_nf
    _ = _ := by rw [B]; field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_01790.main := by
  intro F _ _ _ K h
  obtain ⟨v,hv⟩ := exists_ne (0 : F)
  have H := h 1 (fun _ _ => v)
  simp only [Fin.sum_univ_one, norm_smul, Real.norm_eq_abs, abs_mul, integral_mul_const] at H
  rw [integral_prod_mul (fun x : Fin 1 → ℝ => |x 0|) (fun x : Fin 1 → ℝ => |x 0|)] at H
  simp only [coord, _root_.moment] at H
  have hp : 1 < √(π / 2) := by rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_three]
  constructor
  · have hn := norm_pos_iff.mpr hv
    have hs : 0 < √(π / 2) := by linarith
    field_simp [hs.ne'] at H
    simpa using H
  · exact hp
