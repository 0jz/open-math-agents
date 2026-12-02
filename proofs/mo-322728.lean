import OMAStatements.S_mo_322728

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_322728.main := by
  intro d δ p q hδ hpq hpδ
  dsimp only
  set μ : Measure (Fin d → ℝ) := Measure.pi (fun _ => gaussianReal 0 1) with hμ
  intro a ha h01
  have hp1 : 1 < p := (Real.holderConjugate_iff.mp hpq).1
  have hq1 : 1 < q := (Real.holderConjugate_iff.mp hpq.symm).1
  have hpt : ∀ c x : ℝ, gaussianPDFReal 0 1 x * Real.exp (c * x ^ 2) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-(1/2 - c) * x ^ 2) := by
    intro c x
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have h1int : ∀ c : ℝ, c < 1/2 →
      Integrable (fun t : ℝ => Real.exp (c * t ^ 2)) (gaussianReal 0 1) := by
    intro c hc
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp_rw [toReal_gaussianPDF, smul_eq_mul, hpt]
    exact (integrable_exp_neg_mul_sq (by linarith)).const_mul _
  have h1val : ∀ c : ℝ, ∫ t, Real.exp (c * t ^ 2) ∂(gaussianReal 0 1) =
      √(Real.pi / (1/2 - c)) / √(2 * Real.pi) := by
    intro c
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul, hpt]
    rw [integral_const_mul, integral_gaussian]; ring
  have hprod : ∀ c : ℝ, (fun x : Fin d → ℝ => Real.exp (c * ∑ i, x i ^ 2)) =
      fun x => ∏ i, Real.exp (c * x i ^ 2) := by
    intro c; funext x; rw [Finset.mul_sum, Real.exp_sum]
  have hFint : Integrable (fun x : Fin d → ℝ => Real.exp ((p * δ) * ∑ i, x i ^ 2)) μ := by
    rw [hprod, hμ]
    exact Integrable.fintype_prod (f := fun _ t => Real.exp ((p * δ) * t ^ 2))
      (fun _ => h1int _ (by linarith))
  have hFval : ∫ x, Real.exp ((p * δ) * ∑ i, x i ^ 2) ∂μ =
      (√(Real.pi / (1/2 - p * δ)) / √(2 * Real.pi)) ^ d := by
    rw [hprod, hμ, integral_fintype_prod_eq_prod (f := fun _ t => Real.exp ((p * δ) * t ^ 2))]
    simp only [h1val, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfnn : 0 ≤ᵐ[μ] fun x : Fin d → ℝ => Real.exp (δ * ∑ i, x i ^ 2) :=
    ae_of_all _ fun x => (Real.exp_pos _).le
  have hgnn : 0 ≤ᵐ[μ] a := h01.mono fun x hx => hx.1
  have hfmeas : AEStronglyMeasurable (fun x : Fin d → ℝ => Real.exp (δ * ∑ i, x i ^ 2)) μ :=
    (by fun_prop : Continuous fun x : Fin d → ℝ => Real.exp (δ * ∑ i, x i ^ 2)).aestronglyMeasurable
  have hfp : ∀ x : Fin d → ℝ, Real.exp (δ * ∑ i, x i ^ 2) ^ p =
      Real.exp ((p * δ) * ∑ i, x i ^ 2) := by
    intro x; rw [← Real.exp_mul]; congr 1; ring
  have hfLp : MemLp (fun x : Fin d → ℝ => Real.exp (δ * ∑ i, x i ^ 2)) (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff hfmeas (by simp; linarith) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith)]
    simp_rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hfp]
    exact hFint
  have hbd : ∀ᵐ x ∂μ, ‖a x‖ ≤ 1 :=
    h01.mono fun x hx => by rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2
  have hgLp : MemLp a (ENNReal.ofReal q) μ := MemLp.of_bound ha 1 hbd
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hfnn hgnn hfLp hgLp
  simp_rw [hfp] at hH
  rw [hFval] at hH
  have haqm : AEStronglyMeasurable (fun x => a x ^ q) μ :=
    (Real.continuous_rpow_const (by linarith : (0:ℝ) ≤ q)).comp_aestronglyMeasurable ha
  have haq : ∫ x, a x ^ q ∂μ ≤ ∫ x, a x ∂μ := by
    apply integral_mono_ae
    · refine memLp_one_iff_integrable.mp (MemLp.of_bound haqm 1 ?_)
      filter_upwards [h01] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1 _)]
      exact Real.rpow_le_one hx.1 hx.2 (by linarith)
    · exact memLp_one_iff_integrable.mp (MemLp.of_bound ha 1 hbd)
    · filter_upwards [h01] with x hx
      exact (Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 zero_le_one hq1.le).trans_eq
        (Real.rpow_one _)
  have haq0 : 0 ≤ ∫ x, a x ^ q ∂μ :=
    integral_nonneg_of_ae (h01.mono fun x hx => Real.rpow_nonneg hx.1 _)
  have hK : 0 ≤ ((√(Real.pi / (1/2 - p * δ)) / √(2 * Real.pi)) ^ d) ^ (1/p) := by positivity
  calc _ ≤ _ := hH
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow haq0 haq (div_nonneg zero_le_one (by linarith))) hK
