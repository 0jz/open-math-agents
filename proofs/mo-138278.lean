import OMAStatements.S_mo_138278
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral

open MeasureTheory Set Filter
open scoped ContDiff FourierTransform Topology RealInnerProductSpace

namespace OMA.S_mo_138278

noncomputable abbrev planePair : Measure (ℂ × ℂ) := (volume : Measure ℂ).prod volume
noncomputable abbrev posTime : Measure ℝ := volume.restrict (Ioi 0)
noncomputable def logPair (f : ℂ → ℝ) (q : ℂ × ℂ) : ℝ := f q.2 * f q.1 * Real.log (‖q.2 - q.1‖⁻¹)
noncomputable def heatDiff (a t : ℝ) : ℝ := (Real.exp (-(a * t)) - Real.exp (-t)) / t
noncomputable def heatPair (f : ℂ → ℝ) (q : ℂ × ℂ) (t : ℝ) : ℝ := f q.2 * f q.1 * heatDiff (‖q.2 - q.1‖ ^ 2) t
noncomputable def phase (z p : ℂ) : ℂ := Complex.exp ((↑(-2 * Real.pi * ⟪z, p⟫) : ℂ) * Complex.I)
noncomputable def gFreq (t : ℝ) (p : ℂ) : ℝ := Real.pi / t ^ 2 * Real.exp (-(Real.pi ^ 2 / t * ‖p‖ ^ 2))
noncomputable def energyFreq (f : ℂ → ℝ) (p : ℂ) : ℝ := ‖𝓕 (fun z : ℂ => (f z : ℂ)) p‖ ^ 2

lemma expDiffBound (a b t : ℝ) (ht : 0 < t) :
    (Real.exp (-(a * t)) - Real.exp (-(b * t))) / t ≤
      (b - a) * Real.exp (-(a * t)) := by
  rw [div_le_iff₀ ht]
  have h := Real.add_one_le_exp (-((b - a) * t))
  have he : Real.exp (-(b * t)) =
      Real.exp (-(a * t)) * Real.exp (-((b - a) * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-(a * t))).le]

lemma heatDiffNonneg {a t : ℝ} (h : a ≤ 1) (ht : 0 < t) : 0 ≤ heatDiff a t := by
  unfold heatDiff
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right h ht.le]))) ht.le

lemma heatDiffNonpos {a t : ℝ} (h : 1 ≤ a) (ht : 0 < t) : heatDiff a t ≤ 0 := by
  unfold heatDiff
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right h ht.le]))) ht.le

lemma heatDiffInt (a : ℝ) (ha : 0 < a) : IntegrableOn (heatDiff a) (Ioi 0) := by
  have hm : Measurable (heatDiff a) := by unfold heatDiff; fun_prop
  by_cases h : a ≤ 1
  · have hi := integrableOn_exp_mul_Ioi (a := -a) (neg_lt_zero.mpr ha) 0
    refine (hi.const_mul (1 - a)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (heatDiffNonneg h ht)]
    simpa [heatDiff, neg_mul] using expDiffBound a 1 t ht
  · have h' : 1 ≤ a := le_of_not_ge h
    refine ((integrableOn_exp_neg_Ioi 0).const_mul (a - 1)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonpos (heatDiffNonpos h' ht)]
    convert expDiffBound 1 a t ht using 1 <;> simp [heatDiff] <;> ring

lemma heatDiffEval (a : ℝ) (ha : 0 < a) :
    (∫ t in Ioi 0, heatDiff a t) = -Real.log a := by
  have hi : IntegrableOn (fun t : ℝ => t⁻¹ • (Real.exp (-(a * t)) - Real.exp (-(1 * t)))) (Ioi 0) := by
    convert heatDiffInt a ha using 1
    ext t
    simp [heatDiff, div_eq_mul_inv, mul_comm]
  have h := Frullani.integral_Ioi_eq (f := fun t : ℝ => Real.exp (-t))
    ((Real.continuous_exp.comp continuous_neg).locallyIntegrable.locallyIntegrableOn _)
    ha zero_lt_one
    ((Real.continuous_exp.comp continuous_neg).continuousAt (x := 0) |>.continuousWithinAt)
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot) hi
  simpa [heatDiff, div_eq_inv_mul, smul_eq_mul, Real.log_inv] using h

lemma heatDiffNormEval (a : ℝ) (ha : 0 < a) :
    (∫ t in Ioi 0, ‖heatDiff a t‖) = ‖-Real.log a‖ := by
  by_cases h : a ≤ 1
  · rw [Real.norm_of_nonneg (neg_nonneg.mpr (Real.log_nonpos ha.le h)), ← heatDiffEval a ha]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => Real.norm_of_nonneg (heatDiffNonneg h ht))
  · have h' : 1 ≤ a := le_of_not_ge h
    rw [Real.norm_of_nonpos (neg_nonpos.mpr (Real.log_nonneg h')), ← heatDiffEval a ha, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => Real.norm_of_nonpos (heatDiffNonpos h' ht))

lemma heatTime (c : ℝ) (hc : 0 < c) :
    (∫ t : ℝ in Ioi 0, Real.exp (-c / t) / t ^ 2) = c⁻¹ := by
  have hi : (fun x : ℝ => x⁻¹) '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp ha))
    · intro hx
      exact ⟨x⁻¹, mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp hx)), inv_inv x⟩
  have h := integral_image_eq_integral_abs_deriv_smul (f := fun x : ℝ => x⁻¹)
    (f' := fun x => -(x ^ 2)⁻¹) measurableSet_Ioi
    (fun x hx => (hasDerivAt_inv (ne_of_gt hx)).hasDerivWithinAt)
    (fun _ _ _ _ hh => inv_injective hh) (fun x => Real.exp (-c * x))
  rw [hi, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0] at h
  have hh := h.symm
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] at hh
  rw [← hh]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t)), div_eq_mul_inv, mul_comm]

lemma logBall (R : ℝ) : IntegrableOn (fun x : ℂ => Real.log (‖x‖⁻¹)) (Metric.ball 0 R) := by
  refine integrableOn_ball_of_norm_le_rpow (μ := volume) (α := 1) (C := R ^ 2 + 1)
    (by simp [Complex.finrank_real_complex]) (by simp [Complex.finrank_real_complex]) ?_ ?_
  · filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet : MeasurableSet (Metric.ball (0 : ℂ) R))] with x hx
    have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_one]
    by_cases hz : x = 0
    · simp [hz]
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hz
    rw [Real.norm_eq_abs, Real.log_inv, abs_neg, ← div_eq_mul_inv, le_div_iff₀ hn]
    have hp := Real.log_le_sub_one_of_pos hn
    have hm := Real.log_le_sub_one_of_pos (inv_pos.mpr hn)
    rw [Real.log_inv] at hm
    have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by gcongr
    rw [show |Real.log ‖x‖| * ‖x‖ = |Real.log ‖x‖ * ‖x‖| by rw [abs_mul, abs_of_pos hn], abs_le]
    constructor
    · have hh := mul_le_mul_of_nonneg_right hm hn.le
      rw [sub_mul, inv_mul_cancel₀ hn.ne', one_mul, neg_mul] at hh
      nlinarith [sq_nonneg R]
    · nlinarith [mul_le_mul_of_nonneg_right hp hn.le]
  · exact (Real.measurable_log.comp (measurable_norm.inv : Measurable (fun x : ℂ => ‖x‖⁻¹))).aestronglyMeasurable

lemma pairKernelInt (f : ℂ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (k : ℂ → ℝ) (hk : Integrable k) (hm : Measurable k) :
    Integrable (fun q : ℂ × ℂ => f q.2 * f q.1 * k (q.2 - q.1)) planePair := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf
  have hMk (w : ℂ) : Integrable (fun z => ‖f w‖ * M * ‖k (z - w)‖) :=
    ((hk.comp_sub_right w).norm.const_mul _)
  have hmeas : Measurable (fun q : ℂ × ℂ => f q.2 * f q.1 * k (q.2 - q.1)) := by fun_prop
  have hb (w z : ℂ) : ‖f z * f w * k (z - w)‖ ≤ ‖f w‖ * M * ‖k (z - w)‖ := by
    rw [norm_mul, norm_mul, mul_comm ‖f z‖]
    gcongr
    exact hM z
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · refine Eventually.of_forall fun w => (hMk w).mono' ?_ (Eventually.of_forall (hb w))
    exact (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · refine ((hf.integrable_of_hasCompactSupport hc).norm.mul_const (M * ∫ z, ‖k z‖)).mono'
      (hmeas.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun w => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ z, ‖f w‖ * M * ‖k (z - w)‖ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hMk w) (Eventually.of_forall (hb w))
      _ = _ := by rw [integral_const_mul, integral_sub_right_eq_self (f := fun z => ‖k z‖)]; ring

lemma logPairInt (f : ℂ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) : Integrable (logPair f) planePair := by
  obtain ⟨R, _, hR⟩ := hc.exists_pos_le_norm
  let k : ℂ → ℝ := (Metric.ball 0 (R + R)).indicator fun x => Real.log ‖x‖⁻¹
  have hi : Integrable k := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (logBall _)
  have hm : Measurable k := Measurable.indicator (by fun_prop) Metric.isOpen_ball.measurableSet
  refine (pairKernelInt f hf hc k hi hm).congr (Eventually.of_forall fun q => ?_)
  by_cases h : ‖q.2‖ < R ∧ ‖q.1‖ < R
  · have hb : q.2 - q.1 ∈ Metric.ball (0 : ℂ) (R + R) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_sub_le _ _).trans_lt (add_lt_add h.1 h.2)
    simp [logPair, k, indicator_of_mem hb]
  · push Not at h
    by_cases hn : ‖q.2‖ < R
    · simp [logPair, hR _ (h hn)]
    · simp [logPair, hR _ (le_of_not_gt hn)]

lemma ae_off_diag : ∀ᵐ q : ℂ × ℂ ∂planePair, q.2 ≠ q.1 := by
  apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun measurable_snd measurable_fst).compl)).2
  exact Eventually.of_forall fun w => by simp [ae_iff]

lemma heatPairInt (f : ℂ → ℝ) (hf : Continuous f) (hl : Integrable (logPair f) planePair) :
    Integrable (Function.uncurry (heatPair f)) (planePair.prod posTime) := by
  have hm : Measurable (Function.uncurry (heatPair f)) := by
    unfold Function.uncurry heatPair heatDiff
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_off_diag] with q hq
    exact (heatDiffInt _ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hq)))).const_mul (f q.2 * f q.1)
  · refine (hl.norm.const_mul 2).congr ?_
    filter_upwards [ae_off_diag] with q hq
    have hq' := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hq))
    change 2 * ‖logPair f q‖ = ∫ t, ‖heatPair f q t‖ ∂posTime
    simp only [heatPair, norm_mul, integral_const_mul, heatDiffNormEval _ hq', logPair, Real.log_inv,
      Real.log_pow, norm_neg, norm_mul]
    norm_num <;> ring

lemma phase_norm (z p : ℂ) : ‖phase z p‖ = 1 := by simp [phase, Complex.norm_exp]

lemma phase_sub (z w p : ℂ) : phase (z - w) p = phase z p * (starRingEnd ℂ) (phase w p) := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add,
    inner_sub_left, Complex.ofReal_mul, Complex.ofReal_sub]
  congr 1
  push_cast
  ring

lemma gFreq_int (t : ℝ) (ht : 0 < t) : Integrable (fun p => (gFreq t p : ℂ)) := by
  have hb : 0 < (Real.pi ^ 2 / t) := by positivity
  have hb' : 0 < ((↑(Real.pi ^ 2 / t) : ℂ)).re := by rwa [Complex.ofReal_re]
  have hg := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) hb' 0 0
  convert hg.const_mul (↑(Real.pi / t ^ 2) : ℂ) using 1
  ext p
  simp [gFreq, Complex.ofReal_exp, neg_mul]

lemma gFreq_fourier (t : ℝ) (ht : 0 < t) (x : ℂ) :
    (∫ p : ℂ, (gFreq t p : ℂ) * phase x p) = (↑(Real.exp (-(‖x‖ ^ 2 * t)) / t) : ℂ) := by
  have hb : 0 < (Real.pi ^ 2 / t) := by positivity
  have hb' : 0 < ((↑(Real.pi ^ 2 / t) : ℂ)).re := by rwa [Complex.ofReal_re]
  calc
    _ = (↑(Real.pi / t ^ 2) : ℂ) * (𝓕 (fun p : ℂ => Complex.exp (-(↑(Real.pi ^ 2 / t) : ℂ) * ‖p‖ ^ 2))) x := by
      rw [Real.fourier_eq', ← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun p => ?_
      simp only [gFreq, phase, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_pow, neg_mul, mul_assoc, real_inner_comm p x]
      congr 1
      ring
    _ = _ := by
      rw [fourier_gaussian_innerProductSpace hb' x, Complex.finrank_real_complex]
      norm_num [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow]
      have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      rw [show -((Real.pi : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2) / ((Real.pi : ℂ) ^ 2 / t) = -((‖x‖ : ℂ) ^ 2 * t) by field_simp]
      rw [← mul_assoc, show (Real.pi : ℂ) / t ^ 2 * ((Real.pi : ℂ) / ((Real.pi : ℂ) ^ 2 / t)) = (t : ℂ)⁻¹ by field_simp]
      ring

lemma phase_pair (f : ℂ → ℝ) (p : ℂ) :
    (∫ q : ℂ × ℂ, ((f q.2 * f q.1 : ℝ) : ℂ) * phase (q.2 - q.1) p ∂planePair) = (energyFreq f p : ℂ) := by
  let h : ℂ → ℂ := fun z => phase z p * (f z : ℂ)
  have he (q : ℂ × ℂ) : ((f q.2 * f q.1 : ℝ) : ℂ) * phase (q.2 - q.1) p = (starRingEnd ℂ) (h q.1) * h q.2 := by
    simp only [h, phase_sub, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
    ring
  simp_rw [he]
  rw [integral_prod_mul (fun z => (starRingEnd ℂ) (h z)) h, integral_conj, Complex.conj_mul']
  unfold energyFreq
  rw [Real.fourier_eq']
  simp only [Complex.ofReal_pow, h, phase, smul_eq_mul]

lemma castIntegral {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : α → ℝ) :
    (∫ x, (g x : ℂ) ∂μ) = (↑(∫ x, g x ∂μ) : ℂ) := by apply integral_ofReal

lemma gaussianEnergy (f : ℂ → ℝ) (hf : Continuous f) (hi : Integrable f) (t : ℝ) (ht : 0 < t) :
    (∫ q : ℂ × ℂ, f q.2 * f q.1 * (Real.exp (-(‖q.2 - q.1‖ ^ 2 * t)) / t) ∂planePair) =
      ∫ p : ℂ, gFreq t p * energyFreq f p := by
  let H : (ℂ × ℂ) → ℂ → ℂ := fun q p =>
    ((f q.2 * f q.1 : ℝ) : ℂ) * ((gFreq t p : ℂ) * phase (q.2 - q.1) p)
  have HH : Integrable (Function.uncurry H) (planePair.prod volume) := by
    refine ((hi.mul_prod hi).norm.mul_prod (gFreq_int t ht).norm).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry H phase gFreq
      fun_prop
    · refine Eventually.of_forall fun q => ?_
      simp [H, Function.uncurry, norm_mul, phase_norm, mul_comm |f q.1.2| |f q.1.1|]
  have hL (q : ℂ × ℂ) : (∫ p, H q p) = (↑(f q.2 * f q.1 * (Real.exp (-(‖q.2 - q.1‖ ^ 2 * t)) / t)) : ℂ) := by
    simp only [H, integral_const_mul, gFreq_fourier t ht, Complex.ofReal_mul]
  have hR (p : ℂ) : (∫ q, H q p ∂planePair) = (↑(gFreq t p * energyFreq f p) : ℂ) := by
    simp only [H, mul_left_comm _ (↑(gFreq t p) : ℂ), integral_const_mul, phase_pair]
    exact (Complex.ofReal_mul _ _).symm
  have he := integral_integral_swap (f := H) HH
  simp_rw [hL, hR, castIntegral] at he
  exact Complex.ofReal_injective he

lemma energyFreq_cont (f : ℂ → ℝ) (hf : Integrable f) : Continuous (energyFreq f) := by
  have h : Continuous (𝓕 (fun z : ℂ => (f z : ℂ))) := by
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ (E := ℂ)).continuous₂ hf.ofReal
  exact h.norm.pow _

lemma heatPairEnergy (f : ℂ → ℝ) (hf : Continuous f) (hi : Integrable f) (h0 : (∫ z, f z) = 0)
    (t : ℝ) (ht : 0 < t) :
    (∫ q : ℂ × ℂ, heatPair f q t ∂planePair) = ∫ p : ℂ, gFreq t p * energyFreq f p := by
  have hprod := hi.mul_prod hi
  have h₁ : Integrable (fun q : ℂ × ℂ => f q.2 * f q.1 * (Real.exp (-(‖q.2 - q.1‖ ^ 2 * t)) / t)) planePair := by
    refine (hprod.norm.mul_const t⁻¹).mono' (by fun_prop) ?_
    refine Eventually.of_forall fun q => ?_
    simp only [norm_mul, Real.norm_of_nonneg (show 0 ≤ Real.exp (-(‖q.2 - q.1‖ ^ 2 * t)) / t by positivity)]
    rw [mul_comm ‖f q.2‖]
    gcongr
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr ht.le) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have h₂ : Integrable (fun q : ℂ × ℂ => f q.2 * f q.1 * (Real.exp (-t) / t)) planePair := by
    convert hprod.mul_const (Real.exp (-t) / t) using 1
    ext q
    rw [mul_comm (f q.2) (f q.1)]
  have he : (∫ q : ℂ × ℂ, f q.2 * f q.1 * (Real.exp (-t) / t) ∂planePair) = 0 := by
    rw [integral_mul_const]
    have heq : (∫ q : ℂ × ℂ, f q.2 * f q.1 ∂planePair) = ∫ q : ℂ × ℂ, f q.1 * f q.2 ∂planePair :=
      integral_congr_ae (Eventually.of_forall fun q => mul_comm (f q.2) (f q.1))
    rw [heq, integral_prod_mul f f, h0, zero_mul, zero_mul]
  change (∫ q : ℂ × ℂ, f q.2 * f q.1 * ((Real.exp (-(‖q.2 - q.1‖ ^ 2 * t)) - Real.exp (-t)) / t) ∂planePair) = _
  simp_rw [sub_div, mul_sub]
  rw [integral_sub h₁ h₂, he, sub_zero, gaussianEnergy f hf hi t ht]

lemma frequencyInt (f : ℂ → ℝ) (hi : Integrable f)
    (hheat : Integrable (Function.uncurry (heatPair f)) (planePair.prod posTime))
    (hg : ∀ t : ℝ, 0 < t → (∫ q, heatPair f q t ∂planePair) = ∫ p : ℂ, gFreq t p * energyFreq f p) :
    Integrable (fun q : ℝ × ℂ => gFreq q.1 q.2 * energyFreq f q.2) (posTime.prod volume) := by
  have hcont := energyFreq_cont f hi
  have hm : Measurable (fun q : ℝ × ℂ => gFreq q.1 q.2 * energyFreq f q.2) := by
    unfold gFreq
    fun_prop
  have hpos (t : ℝ) (p : ℂ) : 0 ≤ gFreq t p * energyFreq f p := by unfold gFreq energyFreq; positivity
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hgt : Integrable (gFreq t) := by
      have hh := (gFreq_int t ht).re
      change Integrable (fun p => ((gFreq t p : ℂ)).re) _ at hh
      simpa only [Complex.ofReal_re] using hh
    refine (hgt.mul_const ((∫ z : ℂ, ‖f z‖) ^ 2)).mono' (by unfold gFreq; fun_prop) ?_
    refine Eventually.of_forall fun p => ?_
    change ‖gFreq t p * energyFreq f p‖ ≤ _
    rw [Real.norm_of_nonneg (hpos t p)]
    gcongr
    · unfold gFreq
      positivity
    · unfold energyFreq
      gcongr
      rw [Real.fourier_eq]
      apply (norm_integral_le_integral_norm _).trans
      simp only [Circle.norm_smul, Complex.norm_real, le_refl]
  · refine hheat.integral_prod_right.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [Function.uncurry, Real.norm_of_nonneg (hpos t _)] using hg t ht

lemma integrateFrequency (f : ℂ → ℝ)
    (hi : Integrable (fun q : ℝ × ℂ => gFreq q.1 q.2 * energyFreq f q.2) (posTime.prod volume)) :
    (∫ t : ℝ in Ioi 0, ∫ p : ℂ, gFreq t p * energyFreq f p) =
      ∫ p : ℂ, (Real.pi * (Real.pi ^ 2 * ‖p‖ ^ 2)⁻¹) * energyFreq f p := by
  rw [integral_integral_swap (f := fun t p => gFreq t p * energyFreq f p) hi]
  apply integral_congr_ae
  have hne : ∀ᵐ p : ℂ ∂volume, p ≠ 0 := by simp [ae_iff]
  filter_upwards [hne] with p hp
  have hc : 0 < Real.pi ^ 2 * ‖p‖ ^ 2 := by positivity
  calc
    _ = (Real.pi * energyFreq f p) * ∫ t : ℝ in Ioi 0, Real.exp (-(Real.pi ^ 2 * ‖p‖ ^ 2) / t) / t ^ 2 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by dsimp [gFreq]; ring_nf
    _ = _ := by rw [heatTime _ hc]; ring

lemma finalScale (f : ℂ → ℝ) :
    (∫ p : ℂ, (Real.pi * (Real.pi ^ 2 * ‖p‖ ^ 2)⁻¹) * energyFreq f p) / 2 =
       2 * Real.pi * ∫ p : ℂ, ‖fourierHat f p / p‖ ^ 2 := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  let g : ℂ → ℝ := fun p => energyFreq f p / ‖p‖ ^ 2
  have hi : (∫ p : ℂ, ‖fourierHat f p / p‖ ^ 2) = (c ^ 2)⁻¹ * ∫ p : ℂ, g p := by
    calc
      _ = ∫ p : ℂ, (c ^ 4)⁻¹ * g (c⁻¹ • p) := by
        apply integral_congr_ae
        refine Eventually.of_forall fun p => ?_
        dsimp [fourierHat, g, energyFreq]
        rw [show (2 * (Real.pi : ℂ)) = (c : ℂ) by push_cast [c]; rfl]
        let A := ‖𝓕 (fun z : ℂ => (f z : ℂ)) (c⁻¹ • p)‖
        change ‖𝓕 (fun z : ℂ => (f z : ℂ)) (c⁻¹ • p) / (c : ℂ) / p‖ ^ 2 =
          (c ^ 4)⁻¹ * (A ^ 2 / ‖c⁻¹ • p‖ ^ 2)
        rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
        change (A / c / ‖p‖) ^ 2 = (c ^ 4)⁻¹ * (A ^ 2 / (c⁻¹ * ‖p‖) ^ 2)
        by_cases hp : ‖p‖ = 0
        · simp [hp]
        · field_simp [hc.ne', hp]
      _ = _ := by
        rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume g hc.le,
          Complex.finrank_real_complex, smul_eq_mul]
        field_simp [hc.ne']
  rw [hi]
  have h : (∫ p : ℂ, (Real.pi * (Real.pi ^ 2 * ‖p‖ ^ 2)⁻¹) * energyFreq f p) =
      Real.pi⁻¹ * ∫ p : ℂ, g p := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun p => ?_
    dsimp [g]
    by_cases hp : ‖p‖ = 0
    · simp [hp]
    · field_simp [Real.pi_ne_zero, hp]
  rw [h]
  dsimp [c]
  field_simp [Real.pi_ne_zero]

end OMA.S_mo_138278

open OMA.S_mo_138278

theorem OMA.solution : type_of% @OMA.S_mo_138278.main := by
  intro f hf hc h0
  have hfc := hf.continuous
  have hi : Integrable f := hfc.integrable_of_hasCompactSupport hc
  have hl := logPairInt f hfc hc
  have hh := heatPairInt f hfc hl
  have hg := heatPairEnergy f hfc hi h0
  have hfi := frequencyInt f hi hh hg
  have h : (∫ q, ∫ t, heatPair f q t ∂posTime ∂planePair) = 2 * ∫ q, logPair f q ∂planePair := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_off_diag] with q hq
    have hq' := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hq))
    simp only [heatPair, integral_const_mul, heatDiffEval _ hq', logPair, Real.log_inv, Real.log_pow]
    ring
  have hs : (∫ t, ∫ q, heatPair f q t ∂planePair ∂posTime) =
      ∫ t, (∫ p : ℂ, gFreq t p * energyFreq f p) ∂posTime :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => hg t ht)
  rw [← integral_integral_swap (f := heatPair f) hh, h, integrateFrequency f hfi] at hs
  have he := congrArg (fun x : ℝ => x / 2) hs
  rw [finalScale f, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), integral_prod (logPair f) hl] at he
  exact he
