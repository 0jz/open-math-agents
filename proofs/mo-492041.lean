import OMAStatements.S_mo_492041
import Mathlib

namespace OMA.W252
open MeasureTheory

noncomputable def ν : Measure ℝ := volume.restrict (Set.Ioo 0 1)

instance : IsProbabilityMeasure ν := ⟨by simp [ν]⟩

theorem hk : ∀ᵐ x ∂ν, 0 < x ∧ x < 1 := ae_restrict_mem measurableSet_Ioo

theorem int_w (p q : ℝ) (f : Lp ℝ 1 ν) : Integrable (fun x => (p + q * x) * f x) ν := by
  have hf := L1.integrable_coeFn f
  have hm : AEStronglyMeasurable (fun x : ℝ => (p + q * x) * f x) ν :=
    ((measurable_const.add (measurable_const.mul measurable_id)).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  refine (hf.norm.const_mul (|p| + |q|)).mono' hm ?_
  filter_upwards [hk] with x hx
  rw [norm_mul, Real.norm_eq_abs]
  have h1 : |p + q * x| ≤ |p| + |q| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hx.1]
    have := abs_nonneg q
    nlinarith [hx.2]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

noncomputable def ellG (p q : ℝ) : Lp ℝ 1 ν →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, (p + q * x) * f x ∂ν
      map_add' := by
        intro f g
        rw [← integral_add (int_w p q f) (int_w p q g)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx]; simp [mul_add]
      map_smul' := by
        intro c f
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx]; simp; ring }
    (|p| + |q|) (by
      intro f
      have hf := L1.integrable_coeFn f
      show ‖∫ x, (p + q * x) * f x ∂ν‖ ≤ (|p| + |q|) * ‖f‖
      rw [L1.norm_eq_integral_norm, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae (int_w p q f).norm (hf.norm.const_mul _) ?_
      filter_upwards [hk] with x hx
      rw [norm_mul, Real.norm_eq_abs]
      have h1 : |p + q * x| ≤ |p| + |q| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos hx.1]
        have := abs_nonneg q
        nlinarith [hx.2]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

theorem ellG_apply (p q : ℝ) (f : Lp ℝ 1 ν) : ellG p q f = ∫ x, (p + q * x) * f x ∂ν := rfl

theorem ell1_le (f : Lp ℝ 1 ν) : |ellG 0 1 f| ≤ ∫ x, x * |f x| ∂ν := by
  rw [ellG_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards [hk] with x hx
  simp [abs_of_pos hx.1]

theorem ell0_le (f : Lp ℝ 1 ν) : |ellG 1 (-1) f| ≤ ‖f‖ - ∫ x, x * |f x| ∂ν := by
  have hf := L1.integrable_coeFn f
  have hi : Integrable (fun x => x * |f x|) ν := by
    have := (int_w 0 1 f).norm
    refine this.congr ?_
    filter_upwards [hk] with x hx
    simp [abs_of_pos hx.1]
  rw [ellG_apply, ← Real.norm_eq_abs, L1.norm_eq_integral_norm, ← integral_sub hf.norm hi]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards [hk] with x hx
  have : |1 + -1 * x| = 1 - x := by rw [abs_of_pos (by linarith)]; ring
  rw [norm_mul, Real.norm_eq_abs, this, Real.norm_eq_abs]; ring

theorem ell_sum (f : Lp ℝ 1 ν) : ellG 1 (-1) f + ellG 0 1 f = ∫ x, f x ∂ν := by
  rw [ellG_apply, ellG_apply, ← integral_add (int_w _ _ f) (int_w _ _ f)]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem ell1_nonneg (f : Lp ℝ 1 ν) (hf : 0 ≤ f) : 0 ≤ ellG 0 1 f := by
  rw [ellG_apply]
  apply integral_nonneg_of_ae
  filter_upwards [hk, (Lp.coeFn_nonneg f).mpr hf] with x hx h
  have h' : 0 ≤ f x := h
  have : 0 ≤ x * f x := mul_nonneg hx.1.le h'
  simpa using this

theorem ell0_nonneg (f : Lp ℝ 1 ν) (hf : 0 ≤ f) : 0 ≤ ellG 1 (-1) f := by
  rw [ellG_apply]
  apply integral_nonneg_of_ae
  filter_upwards [hk, (Lp.coeFn_nonneg f).mpr hf] with x hx h
  have h' : 0 ≤ f x := h
  exact mul_nonneg (by linarith [hx.2]) h'


theorem nu_real (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    ν.real (Set.Ioo s t) = t - s := by
  have h : Set.Ioo s t ∩ Set.Ioo 0 1 = Set.Ioo s t :=
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hs ht)
  rw [measureReal_def, ν, Measure.restrict_apply measurableSet_Ioo, h, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]

noncomputable def u (s t : ℝ) : Lp ℝ 1 ν :=
  indicatorConstLp 1 (measurableSet_Ioo : MeasurableSet (Set.Ioo s t)) (measure_ne_top ν _)
    (1 / (t - s) : ℝ)

theorem u_spec (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    ‖u s t‖ = 1 ∧ ellG 1 (-1) (u s t) = 1 - (s + t) / 2 ∧ ellG 0 1 (u s t) = (s + t) / 2 := by
  have hpos : 0 < t - s := sub_pos.mpr hst
  have h1 : ellG 0 1 (u s t) = (s + t) / 2 := by
    rw [ellG_apply]
    have e1 : ∫ x, (0 + 1 * x) * (u s t) x ∂ν =
        ∫ x, (Set.Ioo s t).indicator (fun x => x / (t - s)) x ∂ν := by
      apply integral_congr_ae
      filter_upwards [indicatorConstLp_coeFn (μ := ν) (p := 1)
        (hs := (measurableSet_Ioo : MeasurableSet (Set.Ioo s t)))
        (hμs := measure_ne_top ν _) (c := (1 / (t - s) : ℝ))] with x hx
      have hx' : (u s t) x = (Set.Ioo s t).indicator (fun _ => (1 / (t - s) : ℝ)) x := hx
      rw [hx']
      by_cases hmem : x ∈ Set.Ioo s t
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]; ring
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]; ring
    have h : Set.Ioo s t ∩ Set.Ioo 0 1 = Set.Ioo s t :=
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hs ht)
    rw [e1, integral_indicator measurableSet_Ioo, ν, Measure.restrict_restrict measurableSet_Ioo,
      h, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst.le,
      intervalIntegral.integral_div, integral_id]
    field_simp
    ring
  have h2 : ∫ x, (u s t) x ∂ν = 1 := by
    unfold u
    rw [integral_indicatorConstLp, nu_real s t hs hst.le ht, smul_eq_mul]
    field_simp
  refine ⟨?_, ?_, h1⟩
  · unfold u
    rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, nu_real s t hs hst.le ht]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    field_simp
  · have := ell_sum (u s t)
    rw [h1, h2] at this
    linarith

theorem const_spec : ellG 1 (-1) (Lp.const 1 ν (1 : ℝ)) = 1 / 2 ∧
    ellG 0 1 (Lp.const 1 ν (1 : ℝ)) = 1 / 2 := by
  have h1 : ellG 0 1 (Lp.const 1 ν (1 : ℝ)) = 1 / 2 := by
    rw [ellG_apply]
    have e1 : ∫ x, (0 + 1 * x) * (Lp.const 1 ν (1 : ℝ)) x ∂ν = ∫ x, x ∂ν := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_const (p := 1) (μ := ν) (1 : ℝ)] with x hx
      rw [hx]; simp
    rw [e1, ν, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_id]
    norm_num
  have h2 : ∫ x, (Lp.const 1 ν (1 : ℝ)) x ∂ν = 1 := by
    have e1 : ∫ x, (Lp.const 1 ν (1 : ℝ)) x ∂ν = ∫ x, (1 : ℝ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_const (p := 1) (μ := ν) (1 : ℝ)] with x hx
      rw [hx]; simp
    rw [e1]; simp
  have := ell_sum (Lp.const 1 ν (1 : ℝ))
  rw [h1, h2] at this
  exact ⟨by linarith, h1⟩

theorem no_attain (f : Lp ℝ 1 ν) (hn : ‖f‖ ≤ 1) (h1 : ellG 0 1 f = 1) : False := by
  have hf := L1.integrable_coeFn f
  have hi : Integrable (fun x => x * |f x|) ν := by
    refine (int_w 0 1 f).norm.congr ?_
    filter_upwards [hk] with x hx
    simp [abs_of_pos hx.1]
  have a1 := ell1_le f
  have a2 := ell0_le f
  have a3 := abs_nonneg (ellG 1 (-1) f)
  rw [h1, abs_one] at a1
  have hz : ∫ x, (|f x| - x * |f x|) ∂ν = 0 := by
    have e : ∫ x, (|f x| - x * |f x|) ∂ν = ‖f‖ - ∫ x, x * |f x| ∂ν := by
      rw [L1.norm_eq_integral_norm]
      exact integral_sub hf.norm hi
    rw [e]
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae (by
    filter_upwards [hk] with x hx
    have : 0 ≤ |f x| := abs_nonneg _
    show (0 : ℝ) ≤ |f x| - x * |f x|
    nlinarith [hx.2]) (hf.norm.sub hi)).mp hz
  have h0 : ellG 0 1 f = 0 := by
    rw [ellG_apply]
    have : ∫ x, (0 + 1 * x) * f x ∂ν = ∫ x, (0 : ℝ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hk, hae] with x hx hx0
      have hx0' : |f x| - x * |f x| = 0 := hx0
      have h3 : (1 - x) * |f x| = 0 := by linarith
      have h4 : |f x| = 0 := by
        rcases mul_eq_zero.mp h3 with h | h
        · linarith [hx.2]
        · exact h
      rw [abs_eq_zero.mp h4]; ring
    rw [this]; simp
  rw [h0] at h1
  exact zero_ne_one h1


theorem quot (a b : ℝ) (h : (|a| + |b|) / 2 < 1) :
    ∃ f : Lp ℝ 1 ν, ‖f‖ < 1 ∧ 2 * ellG 1 (-1) f = a ∧ 2 * ellG 0 1 f = b := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (2 - |a| - |b|) / 8 := ⟨_, rfl⟩
  have e0 : 0 < ε := by rw [hε]; linarith
  have e1 : ε ≤ 1 / 4 := by rw [hε]; linarith
  obtain ⟨n1, p1, q1⟩ := u_spec 0 (2 * ε) le_rfl (by linarith) (by linarith)
  obtain ⟨n2, p2, q2⟩ := u_spec (1 - 2 * ε) 1 (by linarith) (by linarith) le_rfl
  have hD : 0 < 2 * (1 - 2 * ε) := by linarith
  have hne : (1 - 2 * ε) ≠ 0 := ne_of_gt (by linarith)
  refine ⟨((a * (1 - ε) - b * ε) / (2 * (1 - 2 * ε))) • u 0 (2 * ε) +
    ((b * (1 - ε) - a * ε) / (2 * (1 - 2 * ε))) • u (1 - 2 * ε) 1, ?_, ?_, ?_⟩
  · refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, n1, n2, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_div, abs_div, abs_of_pos hD, ← add_div, div_lt_one hD]
    have b1 : |a * (1 - ε) - b * ε| ≤ |a| * (1 - ε) + |b| * ε := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos e0, abs_of_pos (by linarith : (0 : ℝ) < 1 - ε)]
    have b2 : |b * (1 - ε) - a * ε| ≤ |b| * (1 - ε) + |a| * ε := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos e0, abs_of_pos (by linarith : (0 : ℝ) < 1 - ε)]
    have b3 : |a| * (1 - ε) + |b| * ε + (|b| * (1 - ε) + |a| * ε) = |a| + |b| := by ring
    rw [hε] at b3 ⊢
    rw [hε] at b1 b2
    linarith
  · rw [map_add, map_smul, map_smul, p1, p2, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  · rw [map_add, map_smul, map_smul, q1, q2, smul_eq_mul, smul_eq_mul]
    field_simp
    ring

noncomputable def μ : Measure Bool := (2⁻¹ : ENNReal) • (Measure.dirac false + Measure.dirac true)

instance : IsProbabilityMeasure μ := ⟨by
  rw [μ, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

theorem intμ (g : Bool → ℝ) : ∫ y, g y ∂μ = (g false + g true) / 2 := by
  rw [μ, integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  simp
  ring

noncomputable def E0 : Lp ℝ 1 μ :=
  indicatorConstLp 1 (MeasurableSet.singleton false) (measure_ne_top μ _) (1 : ℝ)

noncomputable def E1 : Lp ℝ 1 μ :=
  indicatorConstLp 1 (MeasurableSet.singleton true) (measure_ne_top μ _) (1 : ℝ)

noncomputable def emb (a b : ℝ) : Lp ℝ 1 μ := a • E0 + b • E1

theorem emb_coe (a b : ℝ) : ∀ᵐ y ∂μ, (emb a b) y = if y then b else a := by
  filter_upwards [Lp.coeFn_add (a • E0) (b • E1), Lp.coeFn_smul a E0, Lp.coeFn_smul b E1,
    indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := MeasurableSet.singleton false)
      (hμs := measure_ne_top μ _) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := MeasurableSet.singleton true)
      (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with y h1 h2 h3 h4 h5
  have h4' : E0 y = Set.indicator {false} (fun _ => (1 : ℝ)) y := h4
  have h5' : E1 y = Set.indicator {true} (fun _ => (1 : ℝ)) y := h5
  show (a • E0 + b • E1) y = _
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4', h5']
  cases y <;> simp

theorem emb_int (a b : ℝ) : ∫ y, (emb a b) y ∂μ = (a + b) / 2 := by
  rw [integral_congr_ae (emb_coe a b), intμ]
  simp

theorem emb_norm (a b : ℝ) : ‖emb a b‖ = (|a| + |b|) / 2 := by
  have : ∀ᵐ y ∂μ, ‖(emb a b) y‖ = if y then |b| else |a| := by
    filter_upwards [emb_coe a b] with y hy
    rw [hy]; cases y <;> simp
  rw [L1.norm_eq_integral_norm, integral_congr_ae this, intμ]
  simp

theorem emb_surj (g : Lp ℝ 1 μ) : ∃ a b, g = emb a b :=
  ⟨g false, g true, Lp.ext (by
    filter_upwards [emb_coe (g false) (g true)] with y hy
    rw [hy]; cases y <;> rfl)⟩

theorem emb_sub (a b a' b' : ℝ) : emb a b - emb a' b' = emb (a - a') (b - b') := by
  simp only [emb, sub_smul]; abel

theorem emb_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ emb a b := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [emb_coe a b] with y hy
  show (0 : ℝ) ≤ (emb a b) y
  rw [hy]; cases y <;> simpa

theorem emb_one : emb 1 1 = Lp.const 1 μ (1 : ℝ) :=
  Lp.ext (by
    filter_upwards [emb_coe 1 1, Lp.coeFn_const (p := 1) (μ := μ) (1 : ℝ)] with y h1 h2
    rw [h1, h2]; simp)

noncomputable def T : Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 μ :=
  ((2 : ℝ) • ellG 1 (-1)).smulRight E0 + ((2 : ℝ) • ellG 0 1).smulRight E1

theorem T_apply (f : Lp ℝ 1 ν) : T f = emb (2 * ellG 1 (-1) f) (2 * ellG 0 1 f) := by
  simp [T, emb]

end OMA.W252

open MeasureTheory OMA.S_mo_492041 OMA.W252 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492041.main) := by
  intro h
  have hM : IsMarkovOperator T := by
    refine ⟨?_, ?_, ?_⟩
    · intro f hf
      rw [T_apply]
      have := ell0_nonneg f hf
      have := ell1_nonneg f hf
      exact emb_nonneg _ _ (by linarith) (by linarith)
    · rw [T_apply, const_spec.1, const_spec.2, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
      exact emb_one
    · intro f
      rw [T_apply, emb_int, ← ell_sum]
      ring
  have hball : T '' Metric.ball (0 : Lp ℝ 1 ν) 1 = Metric.ball (0 : Lp ℝ 1 μ) 1 := by
    ext g
    constructor
    · rintro ⟨f, hf, rfl⟩
      rw [mem_ball_zero_iff] at hf ⊢
      rw [T_apply, emb_norm, abs_mul, abs_mul, abs_two]
      have := ell0_le f
      have := ell1_le f
      linarith
    · intro hg
      obtain ⟨a, b, rfl⟩ := emb_surj g
      rw [mem_ball_zero_iff, emb_norm] at hg
      obtain ⟨f, hf1, hf2, hf3⟩ := quot a b hg
      exact ⟨f, mem_ball_zero_iff.mpr hf1, by rw [T_apply, hf2, hf3]⟩
  have key := h ℝ Bool ν μ T hM hball
  rw [closure_ball _ one_ne_zero, closure_ball _ one_ne_zero] at key
  have hg : emb 0 2 ∈ Metric.closedBall (0 : Lp ℝ 1 μ) 1 := by
    rw [mem_closedBall_zero_iff, emb_norm]; norm_num
  rw [← key] at hg
  obtain ⟨f, hf, hTf⟩ := hg
  rw [mem_closedBall_zero_iff] at hf
  rw [T_apply] at hTf
  have hd := emb_sub (2 * ellG 1 (-1) f) (2 * ellG 0 1 f) 0 2
  rw [hTf, sub_self] at hd
  have hn := emb_norm (2 * ellG 1 (-1) f - 0) (2 * ellG 0 1 f - 2)
  rw [← hd, norm_zero] at hn
  have h0 : |2 * ellG 0 1 f - 2| = 0 := by
    have := abs_nonneg (2 * ellG 1 (-1) f - 0)
    have := abs_nonneg (2 * ellG 0 1 f - 2)
    linarith
  have h1 : ellG 0 1 f = 1 := by
    have := abs_eq_zero.mp h0
    linarith
  exact no_attain f hf h1
