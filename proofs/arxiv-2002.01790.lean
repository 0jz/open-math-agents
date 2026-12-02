import OMAStatements.S_arxiv_2002_01790
import Mathlib

namespace OMA.S_arxiv_2002_01790

open MeasureTheory ProbabilityTheory Filter Set

private lemma hasDerivAt_neg_exp_half_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ => -Real.exp (-(t ^ 2 / 2))) (x * Real.exp (-(x ^ 2 / 2))) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x :=
    (((hasDerivAt_pow 2 x).div_const 2).neg).congr_deriv (by ring)
  exact (((Real.hasDerivAt_exp _).comp x h1).neg).congr_deriv (by ring)

private lemma tendsto_neg_exp_half_sq :
    Tendsto (fun t : ℝ => -Real.exp (-(t ^ 2 / 2))) atTop (nhds 0) := by
  have hsq : Tendsto (fun t : ℝ => -(t ^ 2 / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  simpa using (Real.tendsto_exp_atBot.comp hsq).neg

private lemma integral_Ioi_mul_exp :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-(x ^ 2 / 2)) = 1 := by
  have hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x * Real.exp (-(x ^ 2 / 2)) :=
    fun x hx => mul_nonneg (le_of_lt hx) (Real.exp_nonneg _)
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_neg_exp_half_sq 0).continuousAt.continuousWithinAt
    (fun x _ => hasDerivAt_neg_exp_half_sq x) hnn tendsto_neg_exp_half_sq
  simpa using hint

private lemma integral_abs_exp :
    ∫ x : ℝ, |x| * Real.exp (-(x ^ 2 / 2)) = 2 := by
  have hIoi : ∫ x in Ioi (0 : ℝ), |x| * Real.exp (-(x ^ 2 / 2)) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => by rw [abs_of_pos hx])]
    exact integral_Ioi_mul_exp
  have hIic : ∫ x in Iic (0 : ℝ), |x| * Real.exp (-(x ^ 2 / 2)) = 1 := by
    have h1 := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ => |x| * Real.exp (-(x ^ 2 / 2)))
    simp only [neg_zero, abs_neg, neg_sq] at h1
    rw [← h1]
    exact hIoi
  have hint_pos : IntegrableOn (fun x : ℝ => |x| * Real.exp (-(x ^ 2 / 2))) (Ioi 0) volume := by
    have hint1 : IntegrableOn (fun x : ℝ => x * Real.exp (-(x ^ 2 / 2))) (Ioi 0) volume :=
      integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hasDerivAt_neg_exp_half_sq x)
        (fun x hx => mul_nonneg (le_of_lt hx) (Real.exp_nonneg _)) tendsto_neg_exp_half_sq
    refine hint1.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have hint_neg : IntegrableOn (fun x : ℝ => |x| * Real.exp (-(x ^ 2 / 2))) (Iic 0) volume := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by
      ext x; simp
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun x : ℝ => |x| * Real.exp (-(x ^ 2 / 2)))
      (s := Iic (0 : ℝ))
    rw [hpre] at hmp
    refine hmp.mp ?_
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa [Function.comp_def, abs_neg, neg_sq] using hint_pos
  have hsum : ∫ x : ℝ, |x| * Real.exp (-(x ^ 2 / 2)) =
      (∫ x in Iic (0 : ℝ), |x| * Real.exp (-(x ^ 2 / 2))) +
      (∫ x in Ioi (0 : ℝ), |x| * Real.exp (-(x ^ 2 / 2))) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_neg hint_pos]
  rw [hsum, hIic, hIoi]
  norm_num

private lemma integral_abs_gaussian :
    ∫ x : ℝ, |x| ∂(gaussianReal 0 1) = Real.sqrt (2 / Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  have hpdf : ∀ x : ℝ, gaussianPDFReal 0 1 x • |x| =
      (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-(x ^ 2 / 2))) := by
    intro x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, neg_div]
    ring
  simp_rw [hpdf]
  rw [integral_const_mul, integral_abs_exp]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  field_simp
  nlinarith

private theorem w_main :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] (K : ℝ),
      GaussianAlphaPlus F K → Real.sqrt (Real.pi / 2) ≤ K ∧ 1 < Real.sqrt (Real.pi / 2) := by
  intro F _ _ _ K hK
  have hgt1 : 1 < Real.sqrt (Real.pi / 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    have := Real.pi_gt_three
    linarith
  refine ⟨?_, hgt1⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 := hK 1 (fun _ _ => x)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, norm_smul,
    Real.norm_eq_abs, abs_mul] at h1
  let : Unique (Fin 1 × Fin 1) :=
    ⟨⟨(0, 0)⟩, fun ⟨a, b⟩ => by fin_cases a; fin_cases b; rfl⟩
  have hL : ∫ g : Fin 1 × Fin 1 → ℝ, |g (0, 0)| * ‖x‖
      ∂(Measure.pi fun _ : Fin 1 × Fin 1 => gaussianReal 0 1) =
      ‖x‖ * Real.sqrt (2 / Real.pi) := by
    have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1 × Fin 1) ℝ)
        (Measure.pi fun _ : Fin 1 × Fin 1 => gaussianReal 0 1) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin 1 × Fin 1 => gaussianReal 0 1) default
    have heq := hmp.integral_comp' (g := fun t : ℝ => |t| * ‖x‖)
    change ∫ g : Fin 1 × Fin 1 → ℝ, |g (0, 0)| * ‖x‖ ∂_ = _ at heq
    rw [heq, integral_mul_const, integral_abs_gaussian, mul_comm]
  have hR : ∫ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), |p.1 0| * |p.2 0| * ‖x‖
      ∂((Measure.pi fun _ : Fin 1 => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin 1 => gaussianReal 0 1)) =
      ‖x‖ * (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) := by
    rw [integral_mul_const,
      integral_prod_mul (f := fun g : Fin 1 → ℝ => |g 0|) (g := fun g : Fin 1 → ℝ => |g 0|)]
    have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
        (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) default
    have heq := hmp.integral_comp' (g := fun t : ℝ => |t|)
    change ∫ g : Fin 1 → ℝ, |g 0| ∂_ = _ at heq
    rw [heq, integral_abs_gaussian, mul_comm]
  rw [hL, hR] at h1
  have hsqrt_pos : 0 < Real.sqrt (2 / Real.pi) :=
    Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)
  have hle : 1 ≤ K * Real.sqrt (2 / Real.pi) := by
    nlinarith [mul_pos hnx hsqrt_pos]
  have hinv : Real.sqrt (Real.pi / 2) = (Real.sqrt (2 / Real.pi))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  rw [hinv, inv_le_iff_one_le_mul₀ hsqrt_pos]
  linarith

end OMA.S_arxiv_2002_01790

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_01790.main := OMA.S_arxiv_2002_01790.w_main
