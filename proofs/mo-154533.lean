import OMAStatements.S_mo_154533

open Filter MeasureTheory intervalIntegral

namespace OMA.MellinCounterexample

lemma norm_gamma_half (s : ℂ) (hs : s.re = -(1 / 2 : ℝ)) :
    ‖Complex.Gamma s‖ ≤ 2 * Real.Gamma (1 / 2) := by
  have hne : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    norm_num at hs
  have hpos : 0 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re, hs]
    norm_num
  have h : ‖Complex.Gamma (s + 1)‖ ≤ Real.Gamma (1 / 2) := by
    rw [Complex.Gamma_eq_integral hpos, Complex.GammaIntegral,
      Real.Gamma_eq_integral (by norm_num : 0 < (1 / 2 : ℝ))]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.add_re, Complex.one_re, hs]
    norm_num
  rw [Complex.Gamma_add_one s hne, norm_mul] at h
  have hsize : (1 / 2 : ℝ) ≤ ‖s‖ := by
    simpa [hs, abs_of_nonpos (show -(1 / 2 : ℝ) ≤ 0 by norm_num)] using Complex.abs_re_le_norm s
  have hprod := mul_le_mul_of_nonneg_right hsize (norm_nonneg (Complex.Gamma s))
  linarith

lemma gaussian_norm (σ t : ℝ) :
    ‖Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I)^2)‖ = Real.exp (σ^2 - t^2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im]

lemma strip_bound : ∀ σ : ℝ, ((-1 : ℝ) : EReal) < (σ : EReal) →
    (σ : EReal) < ((0 : ℝ) : EReal) → ∀ t : ℝ,
    ‖Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I)^2)‖ <
      Real.exp 2 * Real.exp ((Real.pi / 2) * |t|) := by
  intro σ ha hb t
  have ha' : -1 < σ := EReal.coe_lt_coe_iff.mp ha
  have hb' : σ < 0 := EReal.coe_lt_coe_iff.mp hb
  rw [gaussian_norm, ← Real.exp_add, Real.exp_lt_exp]
  have hσ : σ^2 < 1 := by nlinarith [mul_pos (show 0 < 1 + σ by linarith) (show 0 < 1 - σ by linarith)]
  have ht : 0 ≤ (Real.pi / 2) * |t| := by positivity
  nlinarith [sq_nonneg t]

noncomputable def line (t : ℝ) : ℂ := ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I

lemma line_re (t : ℝ) : (line t).re = -(1 / 2 : ℝ) := by
  simp [line, Complex.add_re, Complex.mul_re]

noncomputable def kernel (x t : ℝ) : ℂ :=
  Complex.Gamma (line t) * Complex.exp (line t ^ 2) * ((x : ℂ) ^ (-(line t)))

noncomputable def normalizer : ℂ := ((2 : ℂ) * (Real.pi : ℂ))⁻¹

noncomputable def constant : ℝ := 2 * Real.Gamma (1 / 2) * Real.exp ((-(1 / 2 : ℝ))^2)

noncomputable def gauss (t : ℝ) : ℝ := Real.exp (-(t^2))

lemma norm_kernel (x : ℝ) (hx : 0 < x) (t : ℝ) :
    ‖kernel x t‖ ≤ (constant * x ^ (1 / 2 : ℝ)) * gauss t := by
  rw [kernel, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Complex.neg_re, line_re, neg_neg]
  rw [show ‖Complex.exp (line t ^ 2)‖ = Real.exp ((-(1 / 2 : ℝ))^2 - t^2) from gaussian_norm _ _,
    sub_eq_add_neg, Real.exp_add]
  unfold constant gauss
  calc
    _ ≤ 2 * Real.Gamma (1 / 2) * (Real.exp ((-(1 / 2 : ℝ))^2) * Real.exp (-(t^2))) *
        x ^ (1 / 2 : ℝ) := by gcongr; exact norm_gamma_half _ (line_re _)
    _ = _ := by ring

lemma continuous_kernel (x : ℝ) (hx : 0 < x) : Continuous (kernel x) := by
  have hline : Continuous line := by unfold line; fun_prop
  have hgam : Continuous (fun t => Complex.Gamma (line t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply ContinuousAt.comp (f := line) _ hline.continuousAt
    apply Complex.continuousAt_Gamma
    intro m hm
    have he := congrArg Complex.re hm
    simp [line_re, Complex.neg_re] at he
    have he' : (1 / 2 : ℝ) = (m : ℝ) := by simpa using he
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · norm_num [hm0] at he'
    · have hp : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
      linarith
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  unfold kernel
  simp only [Complex.cpow_def_of_ne_zero hx']
  fun_prop

lemma integrable_gauss : Integrable gauss := by
  unfold gauss
  simpa using (integrable_exp_neg_mul_sq (b := 1) (by norm_num))

lemma integrable_kernel (x : ℝ) (hx : 0 < x) : Integrable (kernel x) := by
  refine (integrable_gauss.const_mul (constant * x ^ (1 / 2 : ℝ))).mono'
    (continuous_kernel x hx).aestronglyMeasurable ?_
  exact Eventually.of_forall (norm_kernel x hx)

noncomputable def g (x : ℝ) : ℂ := normalizer * ∫ t, kernel x t

lemma g_zero_limit : Tendsto g (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  let K : ℝ := ‖normalizer‖ * (constant * ∫ t, gauss t)
  have hpow : Tendsto (fun x : ℝ => x ^ (1 / 2 : ℝ)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun x : ℝ => x ^ (1 / 2 : ℝ)) := by fun_prop (disch := positivity)
    have hzero : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    have ht := hcont.continuousAt (x := (0 : ℝ)) |>.continuousWithinAt (s := Set.Ioi (0 : ℝ))
    simpa only [ContinuousWithinAt, hzero] using ht
  have hK : Tendsto (fun x : ℝ => K * x ^ (1 / 2 : ℝ)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow (a := K)
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg (g x)) ?_ hK
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with x hx
  have hmono := integral_mono_ae (integrable_kernel x hx).norm
    (integrable_gauss.const_mul (constant * x ^ (1 / 2 : ℝ)))
    (Eventually.of_forall (norm_kernel x hx))
  rw [MeasureTheory.integral_const_mul] at hmono
  unfold g
  rw [norm_mul]
  calc
    _ ≤ ‖normalizer‖ * ∫ t, ‖kernel x t‖ :=
      mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) (norm_nonneg _)
    _ ≤ ‖normalizer‖ * ((constant * x ^ (1 / 2 : ℝ)) * ∫ t, gauss t) :=
      mul_le_mul_of_nonneg_left hmono (norm_nonneg _)
    _ = _ := by dsimp [K]; ring

end OMA.MellinCounterexample

open OMA.MellinCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154533.main) := by
  intro h
  have hlim := h ((-1 : ℝ) : EReal) ((0 : ℝ) : EReal)
    (EReal.coe_lt_coe_iff.mpr (by norm_num))
    (fun s => Complex.exp (s ^ 2)) ⟨Real.exp 2, Real.exp_pos _, strip_bound⟩ (-(1 / 2))
    (EReal.coe_lt_coe_iff.mpr (by norm_num)) (EReal.coe_lt_coe_iff.mpr (by norm_num)) g
  have hg : Tendsto g (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Complex.exp ((0 : ℂ) ^ 2))) := by
    apply hlim
    intro x hx
    change (∀ u v : ℝ, IntervalIntegrable (kernel x) volume u v) ∧ _
    refine ⟨fun u v => (integrable_kernel x hx).intervalIntegrable, ?_⟩
    change Tendsto (fun p : ℝ × ℝ => normalizer * (∫ t in p.1..p.2, kernel x t))
      ((atBot : Filter ℝ) ×ˢ (atTop : Filter ℝ)) (nhds (g x))
    exact tendsto_const_nhds.mul (intervalIntegral_tendsto_integral (integrable_kernel x hx) tendsto_fst tendsto_snd)
  have hne : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by infer_instance
  have he := tendsto_nhds_unique g_zero_limit hg
  simp at he
