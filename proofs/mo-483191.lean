import OMAStatements.S_mo_483191

open MeasureTheory Set Filter
open scoped FourierTransform

open OMA.S_mo_483191

theorem OMA.solution : type_of% @OMA.S_mo_483191.main := by
  intro f hf_even hf_cont hf_int hF_int
  let F : ℝ → ℂ := 𝓕 (fun y => (f y : ℂ))
  have hF_expr : ∀ t : ℝ, F t =
      ∫ y : ℝ, Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) * (f y : ℂ) := by
    intro t
    dsimp [F]
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
  have h_integrand_int : ∀ t : ℝ,
      Integrable (fun y : ℝ =>
        Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) * (f y : ℂ)) := by
    intro t
    refine Integrable.mono' hf_int.norm ?_ ?_
    · exact ((Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp hf_cont)).aestronglyMeasurable)
    · refine Eventually.of_forall fun y => ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hF_im : ∀ t : ℝ, (F t).im = 0 := by
    intro t
    rw [hF_expr t, ← RCLike.im_eq_complex_im, ← integral_im (h_integrand_int t)]
    simp only [RCLike.im_eq_complex_im]
    have h_im_eq : ∀ y : ℝ,
        (Complex.exp (↑(-2 * Real.pi * y * t) * Complex.I) * (f y : ℂ)).im =
          -(Real.sin (2 * Real.pi * y * t) * f y) := by
      intro y
      rw [Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re,
        Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
      have h_neg : -2 * Real.pi * y * t = -(2 * Real.pi * y * t) := by ring
      rw [h_neg, Real.sin_neg]
      ring
    simp_rw [h_im_eq]
    have h_odd : ∀ y : ℝ,
        -(Real.sin (2 * Real.pi * (-y) * t) * f (-y)) =
          -(-(Real.sin (2 * Real.pi * y * t) * f y)) := by
      intro y
      rw [hf_even y]
      simp only [show 2 * Real.pi * (-y) * t = -(2 * Real.pi * y * t) by ring,
        Real.sin_neg]
      ring
    have h_neg_int := integral_neg_eq_self (μ := volume)
      (fun y : ℝ => -(Real.sin (2 * Real.pi * y * t) * f y))
    have h_neg_int2 :
        (∫ y : ℝ, -(Real.sin (2 * Real.pi * (-y) * t) * f (-y))) =
          -(∫ y : ℝ, -(Real.sin (2 * Real.pi * y * t) * f y)) := by
      simp_rw [h_odd, integral_neg]
    linarith
  refine ⟨hF_im, ?_⟩
  let g : ℝ → ℝ := fun t => (F t).re
  have hg_re : ∀ t : ℝ, g t = ∫ y : ℝ, f y * Real.cos (2 * Real.pi * y * t) := by
    intro t
    dsimp [g]
    rw [hF_expr t, ← RCLike.re_eq_complex_re, ← integral_re (h_integrand_int t)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [RCLike.re_eq_complex_re]
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [show -2 * Real.pi * y * t = -(2 * Real.pi * y * t) by ring, Real.cos_neg, mul_comm]
  have hg_even : ∀ t : ℝ, g (-t) = g t := by
    intro t
    rw [hg_re (-t), hg_re t]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [show 2 * Real.pi * y * (-t) = -(2 * Real.pi * y * t) by ring, Real.cos_neg]
  have hg_int : Integrable g := Complex.reCLM.integrable_comp hF_int
  have hg_total : ∫ t : ℝ, g t = f 0 := by
    have hinv := congr_fun ((Complex.continuous_ofReal.comp hf_cont).fourierInv_fourier_eq
      hf_int.ofReal hF_int) 0
    rw [Real.fourierInv_eq'] at hinv
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul] at hinv
    have h_re_inv := congrArg Complex.re hinv
    change (∫ v : ℝ, F v).re = f 0 at h_re_inv
    rw [← RCLike.re_eq_complex_re, ← integral_re hF_int] at h_re_inv
    simpa [g, RCLike.re_eq_complex_re] using h_re_inv
  have hg_half_Iic : ∫ t in Iic (0 : ℝ), g t = f 0 / 2 := by
    have h_symm : ∫ t in Iic (0 : ℝ), g t = ∫ t in Ici (0 : ℝ), g t := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici]
      rw [← integral_neg_eq_self ((Ici (0 : ℝ)).indicator g)]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      by_cases ht : t ∈ Iic (0 : ℝ)
      · have hnt : -t ∈ Ici (0 : ℝ) := neg_nonneg.mpr (mem_Iic.mp ht)
        rw [indicator_of_mem ht, indicator_of_mem hnt, hg_even]
      · have hnt : -t ∉ Ici (0 : ℝ) := fun h => ht (mem_Iic.mpr (neg_nonneg.mp h))
        rw [indicator_of_notMem ht, indicator_of_notMem hnt]
    have h_split : (∫ t in Iic (0 : ℝ), g t) + ∫ t in Ioi (0 : ℝ), g t = ∫ t : ℝ, g t := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hg_int.integrableOn hg_int.integrableOn, Iic_union_Ioi, setIntegral_univ]
    rw [← integral_Ici_eq_integral_Ioi] at h_split
    linarith
  have hg_Iic_pos : ∀ x : ℝ, 0 ≤ x →
      ∫ t in Iic x, g t = f 0 / 2 + ∫ t in Ioc (0 : ℝ) x, g t := by
    intro x hx
    have h_un : Iic (0 : ℝ) ∪ Ioc (0 : ℝ) x = Iic x := Iic_union_Ioc_eq_Iic hx
    have h_disj : Disjoint (Iic (0 : ℝ)) (Ioc (0 : ℝ) x) :=
      Iic_disjoint_Ioc le_rfl
    rw [← h_un, setIntegral_union h_disj measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn,
      hg_half_Iic]
  have hg_Iic_neg : ∀ x : ℝ, 0 ≤ x →
      ∫ t in Iic (-x), g t = f 0 / 2 - ∫ t in Ioc (0 : ℝ) x, g t := by
    intro x hx
    have h_un : Iic (-x) ∪ Ioc (-x) 0 = Iic (0 : ℝ) :=
      Iic_union_Ioc_eq_Iic (neg_nonpos.mpr hx)
    have h_disj : Disjoint (Iic (-x)) (Ioc (-x) 0) := Iic_disjoint_Ioc le_rfl
    have h_sum := setIntegral_union h_disj measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn
    rw [h_un, hg_half_Iic] at h_sum
    have h_neg_int : ∫ t in Ioc (-x) 0, g t = ∫ t in Ioc (0 : ℝ) x, g t := by
      conv_rhs => rw [← integral_Ico_eq_integral_Ioc]
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ico]
      rw [← integral_neg_eq_self ((Ico (0 : ℝ) x).indicator g)]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      by_cases ht : t ∈ Ioc (-x) 0
      · have hnt : -t ∈ Ico (0 : ℝ) x := ⟨neg_nonneg.mpr ht.2, neg_lt.mp ht.1⟩
        rw [indicator_of_mem ht, indicator_of_mem hnt, hg_even]
      · have hnt : -t ∉ Ico (0 : ℝ) x := fun h => ht ⟨neg_lt.mp h.2, neg_nonneg.mp h.1⟩
        rw [indicator_of_notMem ht, indicator_of_notMem hnt]
    linarith
  have hg_fubini : ∀ x : ℝ, 0 ≤ x →
      ∫ t in Ioc (0 : ℝ) x, g t = ∫ y : ℝ, f y * sineKernel x y := by
    intro x hx
    simp_rw [hg_re]
    have h_prod_int : Integrable (fun p : ℝ × ℝ => f p.2 * Real.cos (2 * Real.pi * p.2 * p.1))
        ((volume.restrict (Ioc (0 : ℝ) x)).prod volume) := by
      have h_one : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) x)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have h_bound_int : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * |f p.2|)
          ((volume.restrict (Ioc (0 : ℝ) x)).prod volume) :=
        h_one.mul_prod hf_int.abs
      refine Integrable.mono' h_bound_int ?_ ?_
      · exact (Continuous.mul (hf_cont.comp continuous_snd) (by fun_prop)).aestronglyMeasurable
      · refine Eventually.of_forall fun p => ?_
        rw [Real.norm_eq_abs, abs_mul, one_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [← integral_prod _ h_prod_int, integral_prod_symm _ h_prod_int]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [integral_const_mul]
    congr 1
    rw [← intervalIntegral.integral_of_le hx]
    by_cases hy : y = 0
    · simp [hy, sineKernel]
    · simp only [sineKernel, if_neg hy]
      have h2piy : 2 * Real.pi * y ≠ 0 := mul_ne_zero (by positivity) hy
      let Φ : ℝ → ℝ := fun t => Real.sin (2 * Real.pi * y * t) / (2 * Real.pi * y)
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
          HasDerivAt Φ (Real.cos (2 * Real.pi * y * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun s => 2 * Real.pi * y * s) (2 * Real.pi * y) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * y)
        have h2 := (Real.hasDerivAt_sin (2 * Real.pi * y * t)).comp t h1
        have h3 := h2.div_const (2 * Real.pi * y)
        rw [mul_div_cancel_right₀ _ h2piy] at h3
        exact h3
      have hint : IntervalIntegrable (fun t => Real.cos (2 * Real.pi * y * t)) volume 0 x :=
        (by fun_prop : Continuous fun t => Real.cos (2 * Real.pi * y * t)).intervalIntegrable 0 x
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp [Φ]
  constructor
  · intro h_nonneg x hx
    have hp := h_nonneg x
    have hn := h_nonneg (-x)
    rw [hg_Iic_pos x hx, hg_fubini x hx] at hp
    rw [hg_Iic_neg x hx, hg_fubini x hx] at hn
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h_bound x
    rcases le_total 0 x with hx | hx
    · rw [hg_Iic_pos x hx, hg_fubini x hx]
      have hb := abs_le.mp (h_bound x hx)
      linarith
    · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
      have h_eq : x = -(-x) := (neg_neg x).symm
      rw [h_eq, hg_Iic_neg (-x) hnx, hg_fubini (-x) hnx]
      have hb := abs_le.mp (h_bound (-x) hnx)
      linarith
