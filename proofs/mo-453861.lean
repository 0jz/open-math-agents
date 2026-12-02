import OMAStatements.S_mo_453861
import Mathlib

namespace OMA.P453861

open MeasureTheory

/-- window indicator -/
noncomputable def ind (l y : ℝ) : ℝ := if Int.fract (l * y / 32) ≤ 1 / 32 then 1 else 0

lemma ind_measurable (l : ℝ) : Measurable (ind l) := by
  unfold ind
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le (measurable_fract.comp (by fun_prop)) measurable_const

lemma ind_nonneg (l y : ℝ) : 0 ≤ ind l y := by unfold ind; split_ifs <;> norm_num

lemma ind_le (l y : ℝ) : ind l y ≤ 1 := by unfold ind; split_ifs <;> norm_num

noncomputable def G (l x y : ℝ) : ℝ := if 30 < l * |y - x| then -((1 + l * |y - x|) ^ 2)⁻¹ else 0

lemma G_measurable (l x : ℝ) : Measurable (G l x) := by
  unfold G
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact measurableSet_lt measurable_const (by fun_prop)

lemma G_le (l x y : ℝ) (hl : 0 < l) : G l x y ≤ 0 := by
  unfold G; split_ifs
  · have : 0 < (1 + l * |y - x|) ^ 2 := by positivity
    have := inv_pos.mpr this; linarith
  · rfl

lemma G_ge (l x y : ℝ) (hl : 0 < l) : -1 ≤ G l x y := by
  unfold G; split_ifs
  · have h1 : 1 ≤ (1 + l * |y - x|) ^ 2 := by
      have : 0 ≤ l * |y - x| := by positivity
      nlinarith
    have := inv_le_one_of_one_le₀ h1; linarith
  · norm_num

lemma G_ii (l x a b : ℝ) (hl : 0 < l) : IntervalIntegrable (G l x) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    (G_measurable l x).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have h1 := G_le l x y hl; have h2 := G_ge l x y hl
  simp only [Real.norm_eq_abs, norm_one]; rw [abs_le]; constructor <;> linarith

lemma right_tail (l x s t : ℝ) (hl : 0 < l) (hxs : x ≤ s) (hst : s ≤ t) :
    -(1 / (31 * l)) ≤ ∫ y in s..t, G l x y := by
  set q := x + 30 / l with hq
  have key : ∀ s', q ≤ s' → s' ≤ t → -(1 / (31 * l)) ≤ ∫ y in s'..t, G l x y := by
    intro s' hqs hst'
    have hpos : ∀ y, s' ≤ y → 0 < 1 + l * (y - x) := by
      intro y hy
      have : 30 / l ≤ y - x := by linarith
      have : 0 ≤ y - x := le_trans (by positivity) this
      positivity
    have hmono : ∫ y in s'..t, (-((1 + l * (y - x)) ^ 2)⁻¹) ≤ ∫ y in s'..t, G l x y := by
      apply intervalIntegral.integral_mono_on hst'
      · apply ContinuousOn.intervalIntegrable
        apply ContinuousOn.neg
        apply ContinuousOn.inv₀ (by fun_prop)
        intro y hy
        rw [Set.uIcc_of_le hst'] at hy
        exact (pow_pos (hpos y hy.1) 2).ne'
      · exact G_ii l x s' t hl
      · intro y hy
        have hyx : 0 ≤ y - x := by
          have : 30 / l ≤ y - x := by linarith [hy.1]
          exact le_trans (by positivity) this
        unfold G
        rw [abs_of_nonneg hyx]
        split_ifs
        · exact le_rfl
        · have : 0 < (1 + l * (y - x)) ^ 2 := pow_pos (hpos y hy.1) 2
          have := inv_pos.mpr this; linarith
    have hcalc : ∫ y in s'..t, (-((1 + l * (y - x)) ^ 2)⁻¹)
        = (1 / l) * (1 + l * (t - x))⁻¹ - (1 / l) * (1 + l * (s' - x))⁻¹ := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => (1 / l) * (1 + l * (y - x))⁻¹)
      · intro y hy
        rw [Set.uIcc_of_le hst'] at hy
        have hne : (1 + l * (y - x)) ≠ 0 := (hpos y hy.1).ne'
        have h1 : HasDerivAt (fun y => 1 + l * (y - x)) l y := by
          have := ((hasDerivAt_id y).sub_const x).const_mul l
          simpa using this.const_add 1
        have h2 := (h1.inv hne).const_mul (1 / l)
        have hl0 : l ≠ 0 := hl.ne'
        refine h2.congr_deriv ?_
        field_simp
      · apply ContinuousOn.intervalIntegrable
        apply ContinuousOn.neg
        apply ContinuousOn.inv₀ (by fun_prop)
        intro y hy
        rw [Set.uIcc_of_le hst'] at hy
        exact (pow_pos (hpos y hy.1) 2).ne'
    have ht : 0 < (1 + l * (t - x)) := hpos t hst'
    have hs : 31 ≤ (1 + l * (s' - x)) := by
      have : 30 / l ≤ s' - x := by linarith
      have := mul_le_mul_of_nonneg_left this hl.le
      rw [mul_div_cancel₀ _ hl.ne'] at this; linarith
    have e1 : 0 ≤ (1 / l) * (1 + l * (t - x))⁻¹ := by positivity
    have e2 : (1 / l) * (1 + l * (s' - x))⁻¹ ≤ 1 / (31 * l) := by
      rw [show 1 / (31 * l) = (1 / l) * 31⁻¹ by field_simp]
      gcongr
    linarith
  rcases le_or_gt t q with htq | htq
  · have : ∫ y in s..t, G l x y = 0 := by
      apply intervalIntegral.integral_zero_ae
      refine ae_of_all _ fun y hy => ?_
      rw [Set.uIoc_of_le hst] at hy
      unfold G
      rw [if_neg]
      push Not
      rw [abs_of_nonneg (by linarith [hy.1])]
      have : y - x ≤ 30 / l := by linarith [hy.2]
      have := mul_le_mul_of_nonneg_left this hl.le
      rwa [mul_div_cancel₀ _ hl.ne'] at this
    rw [this]; have : 0 < 1 / (31 * l) := by positivity
    linarith
  · rcases le_or_gt q s with hqs | hqs
    · exact key s hqs hst
    · rw [← intervalIntegral.integral_add_adjacent_intervals (b := q) (G_ii l x s q hl)
        (G_ii l x q t hl)]
      have : ∫ y in s..q, G l x y = 0 := by
        apply intervalIntegral.integral_zero_ae
        refine ae_of_all _ fun y hy => ?_
        rw [Set.uIoc_of_le hqs.le] at hy
        unfold G
        rw [if_neg]
        push Not
        rw [abs_of_nonneg (by linarith [hy.1])]
        have : y - x ≤ 30 / l := by linarith [hy.2]
        have := mul_le_mul_of_nonneg_left this hl.le
        rwa [mul_div_cancel₀ _ hl.ne'] at this
      rw [this, zero_add]
      exact key q le_rfl htq.le

lemma left_tail (l x s t : ℝ) (hl : 0 < l) (hst : s ≤ t) (htx : t ≤ x) :
    -(1 / (31 * l)) ≤ ∫ y in s..t, G l x y := by
  have e : ∀ y, G l x y = G l (-x) (-y) := by
    intro y; unfold G
    rw [show -y - -x = -(y - x) by ring, abs_neg]
  have : ∫ y in s..t, G l x y = ∫ y in -t..-s, G l (-x) y := by
    simp_rw [e]
    exact intervalIntegral.integral_comp_neg (fun y => G l (-x) y)
  rw [this]
  exact right_tail l (-x) (-t) (-s) hl (by linarith) (by linarith)

lemma K_re (l x y : ℝ) : (OMA.S_mo_453861.K l x y).re
    = Real.cos (l * |x - y|) * ((1 + l * |x - y|) ^ 2)⁻¹ := by
  unfold OMA.S_mo_453861.K
  rw [mul_comm, ← Complex.ofReal_inv, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]

lemma K_norm (l x y : ℝ) (hl : 0 < l) : ‖OMA.S_mo_453861.K l x y‖ ≤ 1 := by
  unfold OMA.S_mo_453861.K
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, Complex.norm_real,
    Real.norm_eq_abs]
  have h1 : 1 ≤ |(1 + l * |x - y|) ^ 2| := by
    rw [abs_of_nonneg (by positivity)]
    have : 0 ≤ l * |x - y| := by positivity
    nlinarith
  exact inv_le_one_of_one_le₀ h1

lemma K_cont (l : ℝ) (hl : 0 < l) :
    Continuous (fun p : ℝ × ℝ => OMA.S_mo_453861.K l p.1 p.2) := by
  unfold OMA.S_mo_453861.K
  apply Continuous.mul
  · apply Continuous.inv₀ (by fun_prop)
    intro p
    rw [Complex.ofReal_ne_zero]
    have : 0 < 1 + l * |p.1 - p.2| := by positivity
    positivity
  · fun_prop

lemma gap (l x y : ℝ) (hl : 0 < l) (k : ℕ) (hkx : (k : ℝ) ≤ l * x / 32) (hxk : l * x / 32 ≤ k + 1 / 32)
    (hy : Int.fract (l * y / 32) ≤ 1 / 32) :
    l * |x - y| ≤ 1 ∨ 31 ≤ l * |y - x| := by
  rw [Int.fract] at hy
  set j := ⌊l * y / 32⌋ with hj
  have hj1 : (j : ℝ) ≤ l * y / 32 := Int.floor_le _
  have e1 : l * |x - y| = |l * x - l * y| := by
    rw [← abs_of_pos hl, ← abs_mul, abs_of_pos hl, mul_sub]
  have e2 : l * |y - x| = |l * x - l * y| := by
    rw [abs_sub_comm, e1]
  rcases lt_trichotomy j (k : ℤ) with h | h | h
  · right
    have : j ≤ (k : ℤ) - 1 := by omega
    have : (j : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast this
    rw [e2, abs_of_nonneg (by linarith)]
    linarith
  · left
    rw [h] at hy hj1
    push_cast at hy hj1
    rw [e1, abs_le]; constructor <;> linarith
  · right
    have : (k : ℤ) + 1 ≤ j := by omega
    have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast this
    rw [e2, abs_of_nonpos (by linarith)]
    linarith

lemma ind_win (l y : ℝ) (k : ℕ) (hky : (k : ℝ) ≤ l * y / 32) (hyk : l * y / 32 ≤ k + 1 / 32) :
    ind l y = 1 := by
  unfold ind
  rw [if_pos]
  have : ⌊l * y / 32⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  rw [Int.fract, this]; push_cast; linarith

lemma re_prod (l x y : ℝ) : (OMA.S_mo_453861.K l x y * ((ind l y : ℝ) : ℂ)).re
    = Real.cos (l * |x - y|) * ((1 + l * |x - y|) ^ 2)⁻¹ * ind l y := by
  rw [Complex.re_mul_ofReal, K_re]

lemma phi_ge (l x y : ℝ) (hl : 0 < l) (k : ℕ) (hkx : (k : ℝ) ≤ l * x / 32)
    (hxk : l * x / 32 ≤ k + 1 / 32) :
    G l x y ≤ (OMA.S_mo_453861.K l x y * ((ind l y : ℝ) : ℂ)).re := by
  rw [re_prod]
  have hG := G_le l x y hl
  unfold ind
  split_ifs with hy
  · rw [mul_one]
    have hd : 0 < (1 + l * |x - y|) ^ 2 := by positivity
    have hi := inv_pos.mpr hd
    rcases gap l x y hl k hkx hxk hy with h | h
    · have hc : 0 ≤ Real.cos (l * |x - y|) := by
        have := Real.one_sub_sq_div_two_le_cos (x := l * |x - y|)
        have : 0 ≤ l * |x - y| := by positivity
        nlinarith
      have := mul_nonneg hc hi.le
      linarith
    · unfold G
      rw [if_pos (by linarith), abs_sub_comm y x]
      have := Real.neg_one_le_cos (l * |x - y|)
      nlinarith
  · rw [mul_zero]; exact hG

lemma prod_bound (l x y : ℝ) (hl : 0 < l) :
    ‖OMA.S_mo_453861.K l x y * ((ind l y : ℝ) : ℂ)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ind_nonneg l y)]
  have := K_norm l x y hl
  have := ind_le l y
  have := ind_nonneg l y
  nlinarith [norm_nonneg (OMA.S_mo_453861.K l x y)]

lemma F_meas (l : ℝ) (hl : 0 < l) :
    Measurable (fun p : ℝ × ℝ => OMA.S_mo_453861.K l p.1 p.2 * ((ind l p.2 : ℝ) : ℂ)) :=
  (K_cont l hl).measurable.mul
    (Complex.measurable_ofReal.comp ((ind_measurable l).comp measurable_snd))

lemma K_cont_y (l x : ℝ) (hl : 0 < l) : Continuous (fun y => OMA.S_mo_453861.K l x y) := by
  unfold OMA.S_mo_453861.K
  apply Continuous.mul
  · apply Continuous.inv₀ (by fun_prop)
    intro p
    rw [Complex.ofReal_ne_zero]
    have : 0 < 1 + l * |x - p| := by positivity
    positivity
  · fun_prop

lemma prod_meas (l x : ℝ) (hl : 0 < l) :
    Measurable (fun y => OMA.S_mo_453861.K l x y * ((ind l y : ℝ) : ℂ)) :=
  (K_cont_y l x hl).measurable.mul (Complex.measurable_ofReal.comp (ind_measurable l))

lemma inner_ii (l x u v : ℝ) (hl : 0 < l) :
    IntervalIntegrable (fun y => OMA.S_mo_453861.K l x y * ((ind l y : ℝ) : ℂ)) volume u v := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun ?_ (ae_of_all _ fun y => ?_)
  · have : Measurable (fun y => OMA.S_mo_453861.K l x y * ((ind l y : ℝ) : ℂ)) :=
      prod_meas l x hl
    exact this.aestronglyMeasurable
  · simp only [norm_one]; exact prod_bound l x y hl

lemma phi_ii (l x u v : ℝ) (hl : 0 < l) :
    IntervalIntegrable (fun y => (OMA.S_mo_453861.K l x y * ((ind l y : ℝ) : ℂ)).re) volume u v := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun ?_ (ae_of_all _ fun y => ?_)
  · have : Measurable (fun y => OMA.S_mo_453861.K l x y * ((ind l y : ℝ) : ℂ)) :=
      prod_meas l x hl
    exact (Complex.measurable_re.comp this).aestronglyMeasurable
  · simp only [norm_one, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (prod_bound l x y hl)

lemma perx (l x : ℝ) (hl : 0 < l) (k : ℕ) (hax : 32 * k / l ≤ x) (hxb : x ≤ (32 * k + 1) / l)
    (hb : (32 * k + 1) / l ≤ 1) :
    1 / (20 * l) ≤ ‖∫ y in (0:ℝ)..1, OMA.S_mo_453861.K l x y * ((ind l y : ℝ) : ℂ)‖ := by
  have hkx : (k : ℝ) ≤ l * x / 32 := by
    rw [div_le_iff₀ hl] at hax; linarith
  have hxk : l * x / 32 ≤ k + 1 / 32 := by
    rw [le_div_iff₀ hl] at hxb; linarith
  set a : ℝ := 32 * k / l
  set b : ℝ := (32 * k + 1) / l
  have ha0 : 0 ≤ a := by positivity
  have hab : b - a = 1 / l := by simp only [a, b]; field_simp; ring
  have hre : ∫ y in (0:ℝ)..1, (OMA.S_mo_453861.K l x y * ((ind l y : ℝ) : ℂ)).re
      = (∫ y in (0:ℝ)..1, OMA.S_mo_453861.K l x y * ((ind l y : ℝ) : ℂ)).re := by
    have := Complex.reCLM.intervalIntegral_comp_comm (inner_ii l x 0 1 hl)
    simpa using this
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [← hre]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (phi_ii l x 0 a hl) (phi_ii l x a 1 hl)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (phi_ii l x a b hl) (phi_ii l x b 1 hl)
  rw [← hsplit, ← hsplit2]
  have h1 : ∫ y in (0:ℝ)..a, G l x y ≤ ∫ y in (0:ℝ)..a, (OMA.S_mo_453861.K l x y * ((ind l y : ℝ) : ℂ)).re :=
    intervalIntegral.integral_mono_on ha0 (G_ii l x 0 a hl) (phi_ii l x 0 a hl)
      (fun y _ => phi_ge l x y hl k hkx hxk)
  have h3 : ∫ y in b..1, G l x y ≤ ∫ y in b..1, (OMA.S_mo_453861.K l x y * ((ind l y : ℝ) : ℂ)).re :=
    intervalIntegral.integral_mono_on hb (G_ii l x b 1 hl) (phi_ii l x b 1 hl)
      (fun y _ => phi_ge l x y hl k hkx hxk)
  have hab' : a ≤ b := by linarith [show 0 < 1 / l by positivity]
  have h2 : ∫ y in a..b, (1 / 8 : ℝ) ≤ ∫ y in a..b, (OMA.S_mo_453861.K l x y * ((ind l y : ℝ) : ℂ)).re := by
    apply intervalIntegral.integral_mono_on hab' intervalIntegrable_const (phi_ii l x a b hl)
    intro y hy
    have hky : (k : ℝ) ≤ l * y / 32 := by
      have := hy.1; simp only [a] at this; rw [div_le_iff₀ hl] at this; linarith
    have hyk : l * y / 32 ≤ k + 1 / 32 := by
      have := hy.2; simp only [b] at this; rw [le_div_iff₀ hl] at this; linarith
    rw [re_prod, ind_win l y k hky hyk, mul_one]
    have hd : l * |x - y| ≤ 1 := by
      have : |x - y| ≤ 1 / l := by
        rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
      calc l * |x - y| ≤ l * (1 / l) := by gcongr
        _ = 1 := by field_simp
    have h0 : 0 ≤ l * |x - y| := by positivity
    have hc : 1 / 2 ≤ Real.cos (l * |x - y|) := by
      have := Real.one_sub_sq_div_two_le_cos (x := l * |x - y|)
      nlinarith
    have hden : ((1 + l * |x - y|) ^ 2)⁻¹ ≥ 1 / 4 := by
      rw [ge_iff_le, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    nlinarith
  have t1 := left_tail l x 0 a hl ha0 hax
  have t3 := right_tail l x b 1 hl hxb hb
  rw [intervalIntegral.integral_const, smul_eq_mul, hab] at h2
  have e : 1 / (20 * l) ≤ 1 / l * (1 / 8) - 1 / (31 * l) - 1 / (31 * l) := by
    rw [show 1 / l * (1 / 8) - 1 / (31 * l) - 1 / (31 * l) = (1 / l) * (15 / 248) by
      field_simp; ring]
    rw [show 1 / (20 * l) = (1 / l) * (1 / 20) by field_simp]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  linarith

lemma outer_ii (l u v : ℝ) (hl : 0 < l) :
    IntervalIntegrable (fun x => ‖∫ y in (0:ℝ)..1, OMA.S_mo_453861.K l x y * ((ind l y : ℝ) : ℂ)‖)
      volume u v := by
  have hm : StronglyMeasurable
      (fun x => ∫ y in (0:ℝ)..1, OMA.S_mo_453861.K l x y * ((ind l y : ℝ) : ℂ)) := by
    have := (F_meas l hl).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioc (0:ℝ) 1))
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact this
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hm.norm.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  simp only [norm_norm, norm_one]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := 1)
    (f := fun y => OMA.S_mo_453861.K l x y * ((ind l y : ℝ) : ℂ))
    (fun y _ => prod_bound l x y hl)
  simpa using this

lemma sum_lb (h : ℝ → ℝ) (hii : ∀ u v, IntervalIntegrable h volume u v) (h0 : ∀ x, 0 ≤ h x)
    (l c : ℝ) (hl : 0 < l)
    (hwin : ∀ k : ℕ, (32 * k + 1) / l ≤ 1 → ∀ x, 32 * k / l ≤ x → x ≤ (32 * k + 1) / l → c ≤ h x) :
    ∀ m : ℕ, (32 * m + 1) / l ≤ 1 → (m + 1) * (c * (1 / l)) ≤ ∫ x in (0:ℝ)..(32 * m + 1) / l, h x := by
  have win : ∀ k : ℕ, (32 * k + 1) / l ≤ 1 →
      c * (1 / l) ≤ ∫ x in (32 * k / l)..((32 * k + 1) / l), h x := by
    intro k hk
    have hle : 32 * (k : ℝ) / l ≤ (32 * k + 1) / l := by
      apply div_le_div_of_nonneg_right (by linarith) hl.le
    have := intervalIntegral.integral_mono_on hle intervalIntegrable_const (hii _ _)
      (fun x hx => hwin k hk x hx.1 hx.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    have e : (32 * k + 1) / l - 32 * k / l = 1 / l := by field_simp; ring
    rw [e] at this; linarith
  intro m
  induction m with
  | zero =>
    intro hm
    have := win 0 (by simpa using hm)
    simpa using this
  | succ m ih =>
    intro hm
    have hm' : (32 * (m : ℝ) + 1) / l ≤ 1 := by
      refine le_trans ?_ hm
      apply div_le_div_of_nonneg_right _ hl.le
      push_cast; linarith
    have i1 := ih hm'
    have i3 := win (m + 1) hm
    have s1 := intervalIntegral.integral_add_adjacent_intervals (a := 0)
      (b := (32 * (m : ℝ) + 1) / l) (c := 32 * ((m : ℝ) + 1) / l) (hii _ _) (hii _ _)
    have s2 := intervalIntegral.integral_add_adjacent_intervals (a := 0)
      (b := 32 * ((m : ℝ) + 1) / l) (c := (32 * ((m : ℝ) + 1) + 1) / l) (hii _ _) (hii _ _)
    have i2 : 0 ≤ ∫ x in (32 * (m : ℝ) + 1) / l..32 * ((m : ℝ) + 1) / l, h x := by
      apply intervalIntegral.integral_nonneg _ (fun x _ => h0 x)
      apply div_le_div_of_nonneg_right _ hl.le
      linarith
    push_cast at i3 ⊢
    linarith

end OMA.P453861

theorem OMA.solution : type_of% @OMA.S_mo_453861.main := by
  refine ⟨1 / 660, by norm_num, fun l hl => ?_⟩
  have hl0 : 0 < l := by linarith
  refine ⟨fun y => ((OMA.P453861.ind l y : ℝ) : ℂ),
    Complex.measurable_ofReal.comp (OMA.P453861.ind_measurable l), fun y => ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (OMA.P453861.ind_nonneg l y)]
    exact OMA.P453861.ind_le l y
  · set m : ℕ := ⌊(l - 1) / 32⌋₊ with hm
    have hm1 : (m : ℝ) ≤ (l - 1) / 32 := Nat.floor_le (by linarith)
    have hm2 : (l - 1) / 32 < m + 1 := Nat.lt_floor_add_one _
    have hb : (32 * (m : ℝ) + 1) / l ≤ 1 := by
      rw [div_le_one hl0]; linarith
    have key := OMA.P453861.sum_lb _ (fun u v => OMA.P453861.outer_ii l u v hl0)
      (fun x => norm_nonneg _) l (1 / (20 * l)) hl0
      (fun k hk x h1 h2 => OMA.P453861.perx l x hl0 k h1 h2 hk) m hb
    have hrest : 0 ≤ ∫ x in (32 * (m : ℝ) + 1) / l..1,
        ‖∫ y in (0:ℝ)..1, OMA.S_mo_453861.K l x y * ((OMA.P453861.ind l y : ℝ) : ℂ)‖ :=
      intervalIntegral.integral_nonneg hb (fun x _ => norm_nonneg _)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (32 * (m : ℝ) + 1) / l)
      (OMA.P453861.outer_ii l _ _ hl0) (OMA.P453861.outer_ii l _ _ hl0)]
    have e : 1 / 660 / l ≤ (m + 1) * (1 / (20 * l) * (1 / l)) := by
      rw [show (m + 1 : ℝ) * (1 / (20 * l) * (1 / l)) = ((m + 1) * 33) * (1 / 660 / l) * (1 / l) by
        field_simp; ring]
      have h33 : l ≤ (m + 1) * 33 := by linarith
      have hpos : 0 < 1 / 660 / l := by positivity
      calc 1 / 660 / l = l * (1 / 660 / l) * (1 / l) := by field_simp
        _ ≤ ((m + 1) * 33) * (1 / 660 / l) * (1 / l) := by gcongr
    linarith
