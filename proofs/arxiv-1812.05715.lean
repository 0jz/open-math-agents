import OMAStatements.S_arxiv_1812_05715
import Mathlib

open MeasureTheory Set Filter
open scoped Topology
open OMA.S_arxiv_1812_05715


lemma testInterior : OMA.S_arxiv_1812_05715.IsInteriorCurve (fun t : ℝ => circleMap (2 * Complex.I) 1 (2 * Real.pi * t)) := by
  have hp := Real.pi_pos
  refine ⟨((contDiff_circleMap _ _).comp (contDiff_const.mul contDiff_id)).contDiffOn, Or.inr ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [circleMap, Complex.exp_two_pi_mul_I]
  · intro x hx y hy h
    simp only [circleMap, Complex.ofReal_one, one_mul, add_right_inj] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    have hi := congrArg Complex.im hn
    simp [Complex.mul_im, Complex.mul_re] at hi
    have he : x = y + (n : ℝ) := by
      apply mul_left_cancel₀ (show (2 * Real.pi) ≠ 0 by positivity)
      linarith only [hi]
    have h₁ : (-1 : ℝ) < n := by linarith [hx.1, hy.2]
    have h₂ : (n : ℝ) < 1 := by linarith [hx.2, hy.1]
    have h₃ : (-1 : ℤ) < n := by exact_mod_cast h₁
    have h₄ : n < 1 := by exact_mod_cast h₂
    have : n = 0 := by omega
    simpa [this] using he
  · intro t ht
    change 0 < (circleMap _ _ _).im
    simp only [circleMap, Complex.ofReal_one, one_mul, Complex.add_im, Complex.exp_ofReal_mul_I_im]
    norm_num [Complex.mul_im]
    linarith [Real.neg_one_le_sin (2 * Real.pi * t)]
  · intro t ht
    have hd := (hasDerivAt_circleMap (2 * Complex.I) 1 (2 * Real.pi * t)).scomp t ((hasDerivAt_id t).const_mul (2 * Real.pi))
    rw [show deriv (fun t : ℝ => circleMap (2 * Complex.I) 1 (2 * Real.pi * t)) t = _ from hd.deriv]
    simpa [circleMap_zero, Real.pi_ne_zero, Complex.I_ne_zero] using (smul_ne_zero (show 2 * Real.pi * 1 ≠ 0 by positivity) (mul_ne_zero (show circleMap 0 1 (2 * Real.pi * t) ≠ 0 by simp [circleMap_zero]) Complex.I_ne_zero))

open Filter Set in
open scoped Topology in
lemma noSubunit {g : ℝ → ℝ} {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (hg0 : ∀ x > 0, 0 ≤ g x) (hg : ∀ x > 0, g x ≤ x) : ¬ Filter.Tendsto (fun x => Real.log (g x) / Real.log x) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  intro h
  have he := h.eventually (isOpen_Ioo.mem_nhds ha)
  have hx : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨x, hr, hpos, hlt⟩ := (he.and (hp.and hx)).exists
  change 0 < Real.log (g x) / Real.log x ∧ Real.log (g x) / Real.log x < 1 at hr
  rcases (hg0 x hpos).eq_or_lt with hz | hgpos
  · simp [← hz] at hr
  · have hlog := Real.log_le_log hgpos (hg x hpos)
    have := (div_lt_iff_of_neg (Real.log_neg hpos hlt)).mp hr.2
    linarith

open OMA.S_arxiv_1812_05715 in
lemma centerMean {f : ℂ → ℂ} (hf : InHardyUnitBall f) : (∫ t : ℝ in (0:ℝ)..1, f (circleMap (2 * Complex.I) 1 (2 * Real.pi * t))) = f (2 * Complex.I) := by
  have hopen : IsOpen upperHalfPlane := isOpen_lt continuous_const Complex.continuous_im
  have h : InnerProductSpace.HarmonicOnNhd f (Metric.closedBall (2 * Complex.I) |(1 : ℝ)|) := by
    intro z hz
    apply AnalyticAt.harmonicAt
    apply hf.1.analyticOnNhd hopen z
    change 0 < z.im
    rw [Metric.mem_closedBall, Complex.dist_eq, abs_one] at hz
    have hi := (abs_le.mp ((Complex.abs_im_le_norm (z - 2 * Complex.I)).trans hz)).1
    norm_num [Complex.mul_im] at hi
    linarith
  rw [← HarmonicOnNhd.circleAverage_eq h]
  simpa only [Real.circleAverage, mul_zero, mul_one] using intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (fun θ => f (circleMap (2 * Complex.I) 1 θ)) (show 2 * Real.pi ≠ 0 by positivity)

private noncomputable def circ (t : ℝ) := circleMap (2 * Complex.I) 1 (2 * Real.pi * t)

private lemma speed (t : ℝ) : 1 ≤ ‖deriv circ t‖ := by
  have h : HasDerivAt circ ((2 * Real.pi) • (circleMap 0 1 (2 * Real.pi * t) * Complex.I)) t := by
    have hd : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) t := by simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi))
    exact (hasDerivAt_circleMap (2 * Complex.I) 1 (2 * Real.pi * t)).scomp t hd
  rw [h.deriv]
  simp [norm_smul, norm_mul, norm_circleMap_zero, abs_of_pos Real.pi_pos]
  linarith [Real.pi_gt_three]

private lemma bound {f : ℂ → ℂ} {e : ℝ} (he : 0 < e) (hf : InHardyUnitBall f) (hc : curveNormSq circ f ≤ ENNReal.ofReal (e ^ 2)) : ‖f (2 * Complex.I)‖ ≤ e := by
  let u := fun t => ‖f (circ t)‖
  have hu : ContinuousOn u (Icc 0 1) := (hf.1.continuousOn.comp testInterior.1.continuousOn testInterior.2.2.1).norm
  have hi : IntegrableOn (fun t => u t ^ 2) (Icc 0 1) := (hu.pow 2).integrableOn_compact isCompact_Icc
  have hsq : (∫ t in Icc (0:ℝ) 1, u t ^ 2) ≤ e ^ 2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg e)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun t => sq_nonneg (u t))]
    refine le_trans (lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_) hc
    exact le_mul_of_one_le_right (sq_nonneg _) (speed t)
  have hmean : ‖f (2 * Complex.I)‖ ≤ ∫ t in Icc (0:ℝ) 1, u t := by
    rw [← centerMean hf, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), integral_Icc_eq_integral_Ioc]
    exact norm_integral_le_integral_norm _
  have hui : IntegrableOn u (Icc 0 1) := hu.integrableOn_compact isCompact_Icc
  have hk : IntegrableOn (fun _ : ℝ => e^2) (Icc 0 1) := integrableOn_const (by simp [Real.volume_Icc])
  have h := integral_mono (hui.const_mul (2*e)) (hi.add hk)
    (fun t => show 2*e*u t ≤ u t ^ 2 + e ^ 2 by nlinarith [sq_nonneg (u t-e)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hi hk, integral_const] at h
  simp [Measure.real, Real.volume_Icc] at h
  nlinarith [mul_le_mul_of_nonneg_left hmean he.le]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_05715.main) := by
  intro H
  obtain ⟨a,ha,hl⟩ := H circ testInterior (2 * Complex.I)
    (by change 0 < (2 * Complex.I).im; norm_num [Complex.mul_im])
    (by
      rintro ⟨t,_,ht⟩
      exact circleMap_ne_center (c := 2 * Complex.I) (θ := 2 * Real.pi * t) (by norm_num : (1:ℝ) ≠ 0) ht)
  have hz (e : ℝ) : ∃ f : ℂ → ℂ, InHardyUnitBall f ∧ curveNormSq circ f ≤ ENNReal.ofReal (e^2) ∧ (0:ℝ) = ‖f (2 * Complex.I)‖ := by
    refine ⟨fun _ => 0, ⟨by fun_prop, ?_⟩, ?_, by simp⟩ <;> simp [curveNormSq]
  have hb (e : ℝ) (he : 0 < e) (r : ℝ) (hr : ∃ f : ℂ → ℂ, InHardyUnitBall f ∧ curveNormSq circ f ≤ ENNReal.ofReal (e^2) ∧ r = ‖f (2 * Complex.I)‖) : r ≤ e := by
    obtain ⟨f,hf,hc,rfl⟩ := hr
    exact bound he hf hc
  apply noSubunit ha (g := optimalValue circ (2 * Complex.I)) _ _ hl
  · intro e he
    exact le_csSup ⟨e, fun r hr => hb e he r hr⟩ (hz e)
  · intro e he
    exact csSup_le ⟨0,hz e⟩ (fun r hr => hb e he r hr)
