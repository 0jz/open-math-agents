import OMAReductions.R_aist_optimal_komlos_constant_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Signing from integrated translation loss for the product-cosine density (Akbas-Sra, Lemma 2.5)

Proves `OMA.R_aist_optimal_komlos_constant_R1.H1`: for the product-cosine probability density
`p_C(x) = ∏ k, C⁻¹ cos²(π x k / (2 C))` supported on the open cube `(-C, C)^d`, if every input
vector `v j` has integrated translation loss
`D(v j) = (1 / 12) ∫ t in 0..6, (6 - t) ∫ x, |p_C(x) - p_C(x - t • v j)| ≤ 1`,
then there exists a signing `ε ∈ {-1, 1}^n` with `|∑ j, ε j * v j i| < C` for all `i`.

The proof proceeds by induction on the number of vectors `n` via a continuous splitting operator
`split p v` on `E × ℝ` defined through the layer-cake length
`levelLen p v z h = volume {u ∈ [-3, 3] | h ≤ p (z - u • v)}`:
1. **Base case (`n = 0`):** By the geometric Hahn-Banach separation theorem
   (`geometric_hahn_banach_point_open`), the mean of any bounded, compactly supported probability
   density supported a.e. inside an open convex set `U` lies strictly in `U`.
2. **Continuous splitting (`split p v`):** Defining
   `splitEnn p v (z, s) = (1 / 6) * volume {h > 0 | s ≤ levelLen p v z h}` for `s ∈ (0, 6)`
   preserves measurability, boundedness, compact support, and total mass `1` (by Tonelli).
   It is monotone in `p` and translation-equivariant in `E`, hence contracts `L¹` translation
   distance and preserves `loss (split p v) (w, 0) ≤ loss p w` for all `w`.
3. **Exact mean and lifted support:** Tonelli's theorem computes
   `mean (split p v) = (mean p, 3 - loss p v)`. Almost everywhere, `0 < split p v (z, s)` forces
   `(z, s)` into the open convex set
   `liftSet U v = {(z, s) | ∃ a b ∈ [-3, 3], z - a • v ∈ U ∧ z - b • v ∈ U ∧ s < b - a}`.
4. **Pullback:** Whenever `(z, β) ∈ liftSet U v` with `β ≥ 2`, witnesses `a, b ∈ [-3, 3]` satisfy
   `b - a > 2`, forcing `-1 ∈ (a, b)` or `1 ∈ (a, b)`, whence convexity of `U` yields
   `z + v ∈ U` or `z - v ∈ U`.
5. **Product-cosine initialization:** Evaluating `∫_{-C}^C cos²(π t / (2 C)) / C = 1` by the
   fundamental theorem of calculus and using evenness (`p_C (-x) = p_C x`) verifies that `p_C`
   has mass `1`, mean `0`, and open convex support `(-C, C)^d`.
-/

namespace AkbasSraH1

open MeasureTheory Set
open scoped ENNReal

/- ### Part 1: Good probability densities and the base case (`n = 0`) -/

/-- Integrated translation loss `D_p(v) = (1/12) ∫₀⁶ (6 - t) ‖p - p(· - t • v)‖₁ dt`. -/
noncomputable def loss {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (p : E → ℝ) (v : E) : ℝ :=
  (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6, (6 - t) * ∫ x, |p x - p (x - t • v)| ∂μ

/-- A bounded, compactly supported probability density supported a.e. inside an open convex set. -/
structure GoodDensity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (U : Set E) (p : E → ℝ) : Prop where
  open_U : IsOpen U
  convex_U : Convex ℝ U
  measurable_p : Measurable p
  nonneg_p : ∀ x, 0 ≤ p x
  bdd_p : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, p x ≤ M
  supp_rad : ∃ R : ℝ, 0 ≤ R ∧ ∀ x, 0 < p x → ‖x‖ ≤ R
  mass_one : ∫⁻ x, ENNReal.ofReal (p x) ∂μ = 1
  ae_supp_U : ∀ᵐ x ∂μ, 0 < p x → x ∈ U

section GoodDensityProps

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} {U : Set E} {p : E → ℝ}

omit [CompleteSpace E] [SecondCountableTopology E] [BorelSpace E] in
private lemma GoodDensity.integrable_p (hp : GoodDensity μ U p) : Integrable p μ := by
  refine ⟨hp.measurable_p.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hp.nonneg_p), hp.mass_one]
  exact ENNReal.one_lt_top

omit [CompleteSpace E] [SecondCountableTopology E] [BorelSpace E] in
private lemma GoodDensity.integral_p (hp : GoodDensity μ U p) : ∫ x, p x ∂μ = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal hp.integrable_p (ae_of_all _ hp.nonneg_p)
  rw [hp.mass_one] at h
  have h0 : 0 ≤ ∫ x, p x ∂μ := integral_nonneg hp.nonneg_p
  have h1 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal h0, ENNReal.toReal_one] at h1
  exact h1

omit [CompleteSpace E] in
private lemma GoodDensity.integrable_smul (hp : GoodDensity μ U p) :
    Integrable (fun x => p x • x) μ := by
  obtain ⟨R, _, hR⟩ := hp.supp_rad
  refine (hp.integrable_p.const_mul R).mono'
    (hp.measurable_p.smul measurable_id).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rcases eq_or_lt_of_le (hp.nonneg_p x) with h0 | hpos
  · rw [← h0]; simp
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg_p x)]
    nlinarith [hR x hpos]

private lemma GoodDensity.mean_mem_U (hp : GoodDensity μ U p) :
    (∫ x, p x • x ∂μ) ∈ U := by
  set m : E := ∫ x, p x • x ∂μ
  by_contra hm
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hp.convex_U hp.open_U hm
  have hfm1 : f m = ∫ x, p x * f x ∂μ := by
    have hcomm := f.integral_comp_comm hp.integrable_smul
    rw [← hcomm]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [map_smul, smul_eq_mul]
  have hfm2 : f m = ∫ x, p x * f m ∂μ := by
    rw [integral_mul_const, hp.integral_p, one_mul]
  have hint1 : Integrable (fun x => p x * f x) μ := by
    have hc := f.integrable_comp hp.integrable_smul
    refine hc.congr (ae_of_all _ fun x => ?_)
    simp
  have hint2 : Integrable (fun x => p x * f m) μ := hp.integrable_p.mul_const (f m)
  have hint_sub : Integrable (fun x => p x * (f x - f m)) μ := by
    refine (hint1.sub hint2).congr (ae_of_all _ fun x => ?_)
    simp [mul_sub]
  have hzero_int : ∫ x, p x * (f x - f m) ∂μ = 0 := by
    have h1 : (fun x => p x * (f x - f m)) = fun x => p x * f x - p x * f m := by
      funext x; ring
    rw [h1, integral_sub hint1 hint2, ← hfm1, ← hfm2, sub_self]
  have hae_nn : 0 ≤ᵐ[μ] fun x => p x * (f x - f m) := by
    filter_upwards [hp.ae_supp_U] with x hx
    rcases eq_or_lt_of_le (hp.nonneg_p x) with h0 | hpos
    · simp [← h0]
    · exact mul_nonneg (hp.nonneg_p x) (sub_nonneg.mpr (hf x (hx hpos)).le)
  have hae_zero : (fun x => p x * (f x - f m)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hae_nn hint_sub).mp hzero_int
  have hp_zero : p =ᵐ[μ] 0 := by
    filter_upwards [hp.ae_supp_U, hae_zero] with x hxU hzx
    change p x * (f x - f m) = 0 at hzx
    change p x = 0
    by_contra hne
    have hpos : 0 < p x := lt_of_le_of_ne (hp.nonneg_p x) (Ne.symm hne)
    have hlt : f m < f x := hf x (hxU hpos)
    nlinarith
  have h0 : ∫ x, p x ∂μ = 0 := by
    simp only [integral_congr_ae hp_zero, Pi.zero_apply, integral_zero]
  linarith [hp.integral_p]

end GoodDensityProps

/- ### Part 2: One-dimensional Lebesgue and triangle integral helpers -/

private lemma lintegral_Ioo_indicator_le {L : ℝ} (hL6 : L ≤ 6) :
    ∫⁻ s in Set.Ioo (0 : ℝ) 6,
      Set.indicator {s : ℝ | s ≤ L} (fun _ => (1 : ℝ≥0∞)) s = ENNReal.ofReal L := by
  have hmeas : MeasurableSet {s : ℝ | s ≤ L} := measurableSet_Iic
  rw [setLIntegral_indicator hmeas, lintegral_one, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter]
  rcases eq_or_lt_of_le hL6 with rfl | hlt
  · have hset : {s : ℝ | s ≤ (6 : ℝ)} ∩ Set.Ioo (0 : ℝ) 6 = Set.Ioo 0 6 := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioo]; exact ⟨fun h => h.2, fun h => ⟨h.2.le, h⟩⟩
    rw [hset, Real.volume_Ioo, sub_zero]
  · have hset : {s : ℝ | s ≤ L} ∩ Set.Ioo (0 : ℝ) 6 = Set.Ioc 0 L := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
      exact ⟨fun ⟨hsL, hs0, _⟩ => ⟨hs0, hsL⟩, fun ⟨hs0, hsL⟩ => ⟨hsL, hs0, hsL.trans_lt hlt⟩⟩
    rw [hset, Real.volume_Ioc, sub_zero]

private lemma lintegral_Ioi_indicator_le (r : ℝ) :
    ∫⁻ h in Set.Ioi (0 : ℝ),
      Set.indicator {h : ℝ | h ≤ r} (fun _ => (1 : ℝ≥0∞)) h = ENNReal.ofReal r := by
  have hmeas : MeasurableSet {h : ℝ | h ≤ r} := measurableSet_Iic
  rw [setLIntegral_indicator hmeas, lintegral_one, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter]
  have hset : {h : ℝ | h ≤ r} ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 r := by
    ext h; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
  rw [hset, Real.volume_Ioc, sub_zero]

private lemma integral_id_eq (a b : ℝ) : ∫ s in a..b, s = (b ^ 2 - a ^ 2) / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => s ^ 2 / 2) x x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by
      simpa [pow_one] using hasDerivAt_pow 2 x
    simpa [mul_div_cancel_left₀ x (by norm_num : (2 : ℝ) ≠ 0)] using h1.div_const 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable a b)]
  ring

private lemma lintegral_Ioo_mul_indicator_le {L : ℝ} (hL0 : 0 ≤ L) (hL6 : L ≤ 6) :
    ∫⁻ s in Set.Ioo (0 : ℝ) 6,
      ENNReal.ofReal s * Set.indicator {s : ℝ | s ≤ L} (fun _ => (1 : ℝ≥0∞)) s =
      ENNReal.ofReal (L ^ 2 / 2) := by
  have hrew : (fun s : ℝ =>
      ENNReal.ofReal s * Set.indicator {s : ℝ | s ≤ L} (fun _ => (1 : ℝ≥0∞)) s) =
      fun s => Set.indicator {s : ℝ | s ≤ L} (fun s : ℝ => ENNReal.ofReal s) s := by
    funext s
    by_cases hs : s ≤ L <;> simp [hs]
  have hmeas : MeasurableSet {s : ℝ | s ≤ L} := measurableSet_Iic
  rw [hrew, setLIntegral_indicator hmeas]
  have hae : ({s : ℝ | s ≤ L} ∩ Set.Ioo (0 : ℝ) 6 : Set ℝ) =ᵐ[volume] Set.Ioc 0 L := by
    rcases eq_or_lt_of_le hL6 with rfl | hlt
    · have hset : {s : ℝ | s ≤ (6 : ℝ)} ∩ Set.Ioo (0 : ℝ) 6 = Set.Ioo 0 6 := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioo]; exact ⟨fun h => h.2, fun h => ⟨h.2.le, h⟩⟩
      rw [hset]
      exact Ioo_ae_eq_Ioc
    · have hset : {s : ℝ | s ≤ L} ∩ Set.Ioo (0 : ℝ) 6 = Set.Ioc 0 L := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun ⟨hsL, hs0, _⟩ => ⟨hs0, hsL⟩, fun ⟨hs0, hsL⟩ => ⟨hsL, hs0, hsL.trans_lt hlt⟩⟩
      rw [hset]
      rfl
  rw [Measure.restrict_congr_set hae]
  have hint : IntegrableOn (fun s : ℝ => s) (Set.Ioc 0 L) volume := continuous_id.integrableOn_Ioc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) L)] (fun s : ℝ => s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hL0,
    integral_id_eq]
  congr 1; ring

private lemma intervalIntegrable_of_bdd {g : ℝ → ℝ} (hm : Measurable g)
    {C : ℝ} (hnn : ∀ t, 0 ≤ g t) (hbdd : ∀ t, g t ≤ C) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  have hIoc : ∀ x y : ℝ, IntegrableOn g (Set.Ioc x y) volume := fun x y => by
    have hfin : volume (Set.Ioc x y) ≠ ∞ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne
    refine (integrableOn_const hfin (C := C)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn t)]
    exact hbdd t
  exact ⟨hIoc a b, hIoc b a⟩

private lemma double_integral_abs_sub_eq {g : ℝ → ℝ} (hm : Measurable g)
    (hnn : ∀ t, 0 ≤ g t) (hbdd : ∀ t, g t ≤ 2) (heven : ∀ t, g (-t) = g t) :
    ∫ u in (-3 : ℝ)..3, ∫ w in (-3 : ℝ)..3, g (w - u) =
      2 * ∫ t in (0 : ℝ)..6, (6 - t) * g t := by
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
    intervalIntegrable_of_bdd hm hnn hbdd
  let F : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, g t
  have hF_cont : Continuous F := intervalIntegral.continuous_primitive (fun a b => hg_int a b) 0
  have hinner : ∀ u : ℝ, ∫ w in (-3 : ℝ)..3, g (w - u) = F (u + 3) + F (3 - u) := by
    intro u
    have hshift : ∀ a b : ℝ, IntervalIntegrable (fun w => g (w - u)) volume a b := fun a b =>
      intervalIntegrable_of_bdd (hm.comp (measurable_id.sub measurable_const))
        (fun w => hnn _) (fun w => hbdd _) a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hshift (-3) u) (hshift u 3)]
    have h1 : ∫ w in (-3 : ℝ)..u, g (w - u) = F (u + 3) := by
      have hcongr : ∀ w : ℝ, g (w - u) = g (u - w) := fun w => by
        rw [← heven (u - w), neg_sub]
      simp_rw [hcongr]
      rw [intervalIntegral.integral_comp_sub_left g u, sub_self, sub_neg_eq_add]
    have h2 : ∫ w in u..3, g (w - u) = F (3 - u) := by
      rw [intervalIntegral.integral_comp_sub_right g u, sub_self]
    rw [h1, h2]
  simp_rw [hinner]
  have hF1 : IntervalIntegrable (fun u => F (u + 3)) volume (-3) 3 :=
    (hF_cont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have hF2 : IntervalIntegrable (fun u => F (3 - u)) volume (-3) 3 :=
    (hF_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hF1 hF2,
    intervalIntegral.integral_comp_add_right F 3,
    intervalIntegral.integral_comp_sub_left F 3]
  norm_num only
  have htri : ∫ s in (0 : ℝ)..6, F s = ∫ t in (0 : ℝ)..6, (6 - t) * g t := by
    have hF_nn : ∀ s ∈ Set.Ioc (0 : ℝ) 6, 0 ≤ F s := fun s hs =>
      intervalIntegral.integral_nonneg hs.1.le (fun t _ => hnn t)
    have hlhs_nn : 0 ≤ ∫ s in (0 : ℝ)..6, F s :=
      intervalIntegral.integral_nonneg (by norm_num) (fun s hs =>
        intervalIntegral.integral_nonneg hs.1 (fun t _ => hnn t))
    have hrhs_nn : 0 ≤ ∫ t in (0 : ℝ)..6, (6 - t) * g t :=
      intervalIntegral.integral_nonneg (by norm_num) (fun t ht =>
        mul_nonneg (by linarith [ht.2]) (hnn t))
    have hint_rhs : IntegrableOn (fun t : ℝ => (6 - t) * g t) (Set.Ioc 0 6) volume := by
      have hfin : volume (Set.Ioc (0 : ℝ) 6) ≠ ∞ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne
      refine (integrableOn_const hfin (C := (12 : ℝ))).mono'
        ((measurable_const.sub measurable_id).mul hm).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [ht.2]) (hnn t))]
      nlinarith [ht.1, ht.2, hnn t, hbdd t]
    have hF_int : IntegrableOn F (Set.Ioc (0 : ℝ) 6) volume := hF_cont.integrableOn_Ioc
    rw [← ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    rw [ofReal_integral_eq_lintegral_ofReal hF_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hF_nn s hs)]
    rw [ofReal_integral_eq_lintegral_ofReal hint_rhs
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using
        mul_nonneg (by linarith [ht.2]) (hnn t))]
    have hstep1 : ∀ s ∈ Set.Ioc (0 : ℝ) 6,
        ENNReal.ofReal (F s) = ∫⁻ t in Set.Ioc (0 : ℝ) 6,
          Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => ENNReal.ofReal (g p.2)) (s, t) := by
      intro s hs
      dsimp [F]
      rw [intervalIntegral.integral_of_le hs.1.le]
      rw [ofReal_integral_eq_lintegral_ofReal (hg_int 0 s).1 (ae_of_all _ hnn)]
      have hset : {t : ℝ | t ≤ s} ∩ Set.Ioc (0 : ℝ) 6 = Set.Ioc 0 s := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc]
        exact ⟨fun ⟨ht1, ht0, _⟩ => ⟨ht0, ht1⟩, fun ⟨ht0, ht1⟩ => ⟨ht1, ht0, ht1.trans hs.2⟩⟩
      have hind : (fun t : ℝ => Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
          (fun p => ENNReal.ofReal (g p.2)) (s, t)) =
          fun t => Set.indicator {t : ℝ | t ≤ s} (fun t => ENNReal.ofReal (g t)) t := by
        funext t; by_cases ht : t ≤ s <;> simp [ht]
      have hmeas : MeasurableSet {t : ℝ | t ≤ s} := measurableSet_Iic
      rw [hind, setLIntegral_indicator hmeas, hset]
    rw [setLIntegral_congr_fun measurableSet_Ioc hstep1]
    have hmeas_ind : Measurable (Function.uncurry fun s t : ℝ =>
        Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => ENNReal.ofReal (g p.2)) (s, t)) := by
      change Measurable (Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p => ENNReal.ofReal (g p.2)))
      exact (ENNReal.measurable_ofReal.comp (hm.comp measurable_snd)).indicator
        (measurableSet_le measurable_snd measurable_fst)
    rw [lintegral_lintegral_swap hmeas_ind.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hind2 : (fun s : ℝ => Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
        (fun p => ENNReal.ofReal (g p.2)) (s, t)) =
        fun s => ENNReal.ofReal (g t) * Set.indicator {s : ℝ | t ≤ s} (fun _ => (1 : ℝ≥0∞)) s := by
      funext s; by_cases hs : t ≤ s <;> simp [hs]
    have hmeas2 : MeasurableSet {s : ℝ | t ≤ s} := measurableSet_Ici
    rw [hind2, lintegral_const_mul _ (measurable_const.indicator hmeas2),
      setLIntegral_indicator hmeas2,
      lintegral_one, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    have hset2 : {s : ℝ | t ≤ s} ∩ Set.Ioc (0 : ℝ) 6 = Set.Icc t 6 := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ht.1.trans_le h1, h2⟩⟩
    rw [hset2, Real.volume_Icc, ← ENNReal.ofReal_mul (hnn t), mul_comm]
  rw [htri]; ring

/- ### Part 3: Continuous layer-cake splitting operator `split` -/

section SplitOperator

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Slice length `volume {u ∈ [-3, 3] | h ≤ p (z - u • v)}`. -/
noncomputable def levelLen (p : E → ℝ) (v : E) (z : E) (h : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Set.Icc (-3 : ℝ) 3,
    Set.indicator {u : ℝ | h ≤ p (z - u • v)} (fun _ => (1 : ℝ≥0∞)) u

/-- Extended-real density of the continuous splitting operator on `E × ℝ`. -/
noncomputable def splitEnn (p : E → ℝ) (v : E) (y : E × ℝ) : ℝ≥0∞ :=
  if y.2 ∈ Set.Ioo (0 : ℝ) 6 then
    ENNReal.ofReal (1 / 6 : ℝ) *
      ∫⁻ h in Set.Ioi (0 : ℝ),
        Set.indicator {h : ℝ | ENNReal.ofReal y.2 ≤ levelLen p v y.1 h} (fun _ => (1 : ℝ≥0∞)) h
  else 0

/-- Real-valued density of the continuous splitting operator on `E × ℝ`. -/
noncomputable def split (p : E → ℝ) (v : E) (y : E × ℝ) : ℝ :=
  (splitEnn p v y).toReal

/-- Lifted open convex set for the pullback step. -/
def liftSet (U : Set E) (v : E) : Set (E × ℝ) :=
  {y : E × ℝ | ∃ a b : ℝ, a ∈ Set.Icc (-3 : ℝ) 3 ∧ b ∈ Set.Icc (-3 : ℝ) 3 ∧
    y.1 - a • v ∈ U ∧ y.1 - b • v ∈ U ∧ y.2 < b - a}

private lemma measurable_of_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f g : α → β} (hf : Measurable f) (h : ∀ x, f x = g x) : Measurable g :=
  (funext h) ▸ hf

section
variable [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

private lemma measurable_levelLen {p : E → ℝ} (hp : Measurable p) (v : E) :
    Measurable (fun zh : E × ℝ => levelLen p v zh.1 zh.2) := by
  let A : Set ((E × ℝ) × ℝ) := {w | w.1.2 ≤ p (w.1.1 - w.2 • v)}
  have hA : MeasurableSet A := measurableSet_le (measurable_snd.comp measurable_fst)
    (hp.comp ((measurable_fst.comp measurable_fst).sub (measurable_snd.smul measurable_const)))
  have hmain : Measurable (fun zh : E × ℝ =>
      ∫⁻ u in Set.Icc (-3 : ℝ) 3, A.indicator (fun _ => (1 : ℝ≥0∞)) (zh, u)) :=
    (measurable_const.indicator hA).lintegral_prod_right'
  refine measurable_of_eq hmain fun zh => ?_
  refine lintegral_congr fun u => ?_
  by_cases hu : zh.2 ≤ p (zh.1 - u • v) <;> simp [A, hu]

private lemma measurable_splitEnn {p : E → ℝ} (hp : Measurable p) (v : E) :
    Measurable (splitEnn p v) := by
  let B : Set ((E × ℝ) × ℝ) := {w | ENNReal.ofReal w.1.2 ≤ levelLen p v w.1.1 w.2}
  have hB : MeasurableSet B := measurableSet_le
    (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_fst))
    ((measurable_levelLen hp v).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hint : Measurable (fun y : E × ℝ =>
      ∫⁻ h in Set.Ioi (0 : ℝ), B.indicator (fun _ => (1 : ℝ≥0∞)) (y, h)) :=
    (measurable_const.indicator hB).lintegral_prod_right'
  have hint' : Measurable (fun y : E × ℝ =>
      ∫⁻ h in Set.Ioi (0 : ℝ),
        Set.indicator {h : ℝ | ENNReal.ofReal y.2 ≤ levelLen p v y.1 h} (fun _ => (1 : ℝ≥0∞)) h) := by
    refine measurable_of_eq hint fun y => lintegral_congr fun h => ?_
    by_cases hh : ENNReal.ofReal y.2 ≤ levelLen p v y.1 h <;> simp [B, hh]
  exact Measurable.ite (measurableSet_Ioo.preimage measurable_snd)
    (hint'.const_mul _) measurable_const

private lemma measurable_split {p : E → ℝ} (hp : Measurable p) (v : E) :
    Measurable (split p v) :=
  ENNReal.measurable_toReal.comp (measurable_splitEnn hp v)

end

private lemma levelLen_le_six (p : E → ℝ) (v : E) (z : E) (h : ℝ) :
    levelLen p v z h ≤ ENNReal.ofReal 6 := by
  calc levelLen p v z h
      ≤ ∫⁻ _ in Set.Icc (-3 : ℝ) 3, (1 : ℝ≥0∞) :=
        lintegral_mono fun u => by
          by_cases hu : h ≤ p (z - u • v) <;> simp [hu]
    _ = volume (Set.Icc (-3 : ℝ) 3) := by
        rw [lintegral_one, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    _ = ENNReal.ofReal 6 := by rw [Real.volume_Icc]; norm_num

private lemma levelLen_ne_top (p : E → ℝ) (v : E) (z : E) (h : ℝ) :
    levelLen p v z h ≠ ∞ :=
  ((levelLen_le_six p v z h).trans_lt ENNReal.ofReal_lt_top).ne

private lemma splitEnn_le_of_bdd {p : E → ℝ} {M : ℝ} (_hM : 0 ≤ M) (hbdd : ∀ x, p x ≤ M)
    (v : E) (y : E × ℝ) : splitEnn p v y ≤ ENNReal.ofReal (M / 6) := by
  unfold splitEnn
  split_ifs with hy
  · have hle : ∫⁻ h in Set.Ioi (0 : ℝ),
        Set.indicator {h : ℝ | ENNReal.ofReal y.2 ≤ levelLen p v y.1 h} (fun _ => (1 : ℝ≥0∞)) h ≤
        ENNReal.ofReal M := by
      rw [← lintegral_Ioi_indicator_le M]
      refine lintegral_mono fun h => ?_
      by_cases hh : h ≤ M
      · by_cases hL : ENNReal.ofReal y.2 ≤ levelLen p v y.1 h <;> simp [hh, hL]
      · have hgt : M < h := lt_of_not_ge hh
        have hlen0 : levelLen p v y.1 h = 0 := by
          unfold levelLen
          have hzero : ∀ u : ℝ,
              Set.indicator {u : ℝ | h ≤ p (y.1 - u • v)} (fun _ => (1 : ℝ≥0∞)) u = 0 := fun u => by
            have hnot : ¬ (h ≤ p (y.1 - u • v)) := not_le.mpr ((hbdd _).trans_lt hgt)
            simp [hnot]
          simp [hzero]
        have hnotL : ¬ (ENNReal.ofReal y.2 ≤ levelLen p v y.1 h) := by
          rw [hlen0]
          exact not_le.mpr (ENNReal.ofReal_pos.mpr hy.1)
        simp [hnotL]
    calc ENNReal.ofReal (1 / 6 : ℝ) *
          ∫⁻ h in Set.Ioi (0 : ℝ),
            Set.indicator {h : ℝ | ENNReal.ofReal y.2 ≤ levelLen p v y.1 h} (fun _ => (1 : ℝ≥0∞)) h
        ≤ ENNReal.ofReal (1 / 6 : ℝ) * ENNReal.ofReal M :=
          mul_le_mul' le_rfl hle
      _ = ENNReal.ofReal (M / 6) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  · exact bot_le

private lemma splitEnn_ne_top {p : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ x, p x ≤ M)
    (v : E) (y : E × ℝ) : splitEnn p v y ≠ ∞ :=
  ((splitEnn_le_of_bdd hM hbdd v y).trans_lt ENNReal.ofReal_lt_top).ne

private lemma ofReal_split_eq_splitEnn {p : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ x, p x ≤ M)
    (v : E) (y : E × ℝ) : ENNReal.ofReal (split p v y) = splitEnn p v y :=
  ENNReal.ofReal_toReal (splitEnn_ne_top hM hbdd v y)

private lemma split_nonneg (p : E → ℝ) (v : E) (y : E × ℝ) : 0 ≤ split p v y :=
  ENNReal.toReal_nonneg

private lemma split_le_of_bdd {p : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ x, p x ≤ M)
    (v : E) (y : E × ℝ) : split p v y ≤ M / 6 := by
  have h := splitEnn_le_of_bdd hM hbdd v y
  rw [← ofReal_split_eq_splitEnn hM hbdd v y] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

private lemma split_mono {f g : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ x, g x ≤ M)
    (hle : ∀ x, f x ≤ g x) (v : E) (y : E × ℝ) : split f v y ≤ split g v y := by
  have hlen : ∀ z h, levelLen f v z h ≤ levelLen g v z h := fun z h =>
    lintegral_mono fun u => by
      by_cases hf : h ≤ f (z - u • v)
      · have hg : h ≤ g (z - u • v) := hf.trans (hle _)
        simp [hf, hg]
      · simp [hf]
  have henn : splitEnn f v y ≤ splitEnn g v y := by
    unfold splitEnn
    split_ifs with hy
    · refine mul_le_mul' le_rfl (lintegral_mono fun h => ?_)
      by_cases h1 : ENNReal.ofReal y.2 ≤ levelLen f v y.1 h
      · have h2 : ENNReal.ofReal y.2 ≤ levelLen g v y.1 h := h1.trans (hlen y.1 h)
        simp [h1, h2]
      · simp [h1]
    · exact le_rfl
  exact (ENNReal.toReal_le_toReal
    (splitEnn_ne_top hM (fun x => (hle x).trans (hbdd x)) v y)
    (splitEnn_ne_top hM hbdd v y)).mpr henn

private lemma split_translate (p : E → ℝ) (v w : E) (y : E × ℝ) :
    split (fun x => p (x - w)) v y = split p v (y - (w, 0)) := by
  rcases y with ⟨z, s⟩
  have hlen : ∀ z' h, levelLen (fun x => p (x - w)) v z' h = levelLen p v (z' - w) h := fun z' h => by
    unfold levelLen
    refine lintegral_congr fun u => ?_
    simp only [sub_right_comm]
  unfold split splitEnn
  change (if s ∈ Set.Ioo (0 : ℝ) 6 then
      ENNReal.ofReal (1 / 6 : ℝ) *
        ∫⁻ h in Set.Ioi (0 : ℝ),
          Set.indicator {h : ℝ | ENNReal.ofReal s ≤ levelLen (fun x => p (x - w)) v z h}
            (fun _ => (1 : ℝ≥0∞)) h
    else 0).toReal =
    (if s - 0 ∈ Set.Ioo (0 : ℝ) 6 then
      ENNReal.ofReal (1 / 6 : ℝ) *
        ∫⁻ h in Set.Ioi (0 : ℝ),
          Set.indicator {h : ℝ | ENNReal.ofReal (s - 0) ≤ levelLen p v (z - w) h}
            (fun _ => (1 : ℝ≥0∞)) h
    else 0).toReal
  simp only [sub_zero, hlen]

section
variable [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

private lemma lintegral_splitEnn_slice {p : E → ℝ} (hp : Measurable p)
    (v : E) (z : E) :
    ∫⁻ s : ℝ, splitEnn p v (z, s) =
      ENNReal.ofReal (1 / 6 : ℝ) *
        ∫⁻ u in Set.Icc (-3 : ℝ) 3, ENNReal.ofReal (p (z - u • v)) := by
  have hrew : (fun s : ℝ => splitEnn p v (z, s)) =
      Set.indicator (Set.Ioo (0 : ℝ) 6) (fun s =>
        ENNReal.ofReal (1 / 6 : ℝ) *
          ∫⁻ h in Set.Ioi (0 : ℝ),
            Set.indicator {h : ℝ | ENNReal.ofReal s ≤ levelLen p v z h} (fun _ => (1 : ℝ≥0∞)) h) := by
    funext s; unfold splitEnn; by_cases hs : s ∈ Set.Ioo (0 : ℝ) 6 <;> simp [hs]
  rw [hrew, lintegral_indicator measurableSet_Ioo]
  have hmeas_len : Measurable (fun h : ℝ => levelLen p v z h) :=
    (measurable_levelLen hp v).comp (measurable_const.prodMk measurable_id)
  have hmeas_sh : Measurable (Function.uncurry fun s h : ℝ =>
      Set.indicator {h : ℝ | ENNReal.ofReal s ≤ levelLen p v z h} (fun _ => (1 : ℝ≥0∞)) h) := by
    have hS : MeasurableSet {q : ℝ × ℝ | ENNReal.ofReal q.1 ≤ levelLen p v z q.2} :=
      measurableSet_le (ENNReal.measurable_ofReal.comp measurable_fst)
        (hmeas_len.comp measurable_snd)
    refine measurable_of_eq ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS) fun q => ?_
    by_cases hq : ENNReal.ofReal q.1 ≤ levelLen p v z q.2 <;> simp [Function.uncurry, hq]
  have hmeas_inner : Measurable (fun s : ℝ =>
      ∫⁻ h in Set.Ioi (0 : ℝ),
        Set.indicator {h : ℝ | ENNReal.ofReal s ≤ levelLen p v z h} (fun _ => (1 : ℝ≥0∞)) h) :=
    hmeas_sh.lintegral_prod_right'
  rw [lintegral_const_mul _ hmeas_inner, lintegral_lintegral_swap hmeas_sh.aemeasurable]
  have hinner : ∀ h : ℝ,
      (∫⁻ s in Set.Ioo (0 : ℝ) 6,
        Set.indicator {h' : ℝ | ENNReal.ofReal s ≤ levelLen p v z h'} (fun _ => (1 : ℝ≥0∞)) h) =
        levelLen p v z h := by
    intro h
    set L : ℝ := (levelLen p v z h).toReal
    have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
    have hL6 : L ≤ 6 := by
      have hle := levelLen_le_six p v z h
      have := (ENNReal.toReal_le_toReal (levelLen_ne_top p v z h) ENNReal.ofReal_lt_top.ne).mpr hle
      rwa [ENNReal.toReal_ofReal (by norm_num)] at this
    have hLeq : ENNReal.ofReal L = levelLen p v z h :=
      ENNReal.ofReal_toReal (levelLen_ne_top p v z h)
    have hcongr : ∀ s ∈ Set.Ioo (0 : ℝ) 6,
        Set.indicator {h' : ℝ | ENNReal.ofReal s ≤ levelLen p v z h'} (fun _ => (1 : ℝ≥0∞)) h =
        Set.indicator {s' : ℝ | s' ≤ L} (fun _ => (1 : ℝ≥0∞)) s := by
      intro s _
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← hLeq]
      by_cases hs : s ≤ L
      · have h1 : ENNReal.ofReal s ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal hs
        simp [hs, h1]
      · have h1 : ¬ (ENNReal.ofReal s ≤ ENNReal.ofReal L) := by
          rw [ENNReal.ofReal_le_ofReal_iff hL0]; exact hs
        simp [hs, h1]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_Ioo_indicator_le hL6, hLeq]
  simp_rw [hinner]
  unfold levelLen
  have hmeas_hu : Measurable (Function.uncurry fun h u : ℝ =>
      Set.indicator {u' : ℝ | h ≤ p (z - u' • v)} (fun _ => (1 : ℝ≥0∞)) u) := by
    have hS : MeasurableSet {q : ℝ × ℝ | q.1 ≤ p (z - q.2 • v)} :=
      measurableSet_le measurable_fst
        (hp.comp (measurable_const.sub (measurable_snd.smul measurable_const)))
    refine measurable_of_eq ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS) fun q => ?_
    by_cases hq : q.1 ≤ p (z - q.2 • v) <;> simp [Function.uncurry, hq]
  rw [lintegral_lintegral_swap hmeas_hu.aemeasurable]
  congr 1
  refine lintegral_congr fun u => ?_
  have hind : (fun h : ℝ =>
      Set.indicator {u' : ℝ | h ≤ p (z - u' • v)} (fun _ => (1 : ℝ≥0∞)) u) =
      Set.indicator {h : ℝ | h ≤ p (z - u • v)} (fun _ => (1 : ℝ≥0∞)) := by
    funext h; by_cases hh : h ≤ p (z - u • v) <;> simp [hh]
  rw [hind, lintegral_Ioi_indicator_le (p (z - u • v))]

private lemma lintegral_splitEnn {μ : Measure E} [SigmaFinite μ] [Measure.IsAddRightInvariant μ]
    {p : E → ℝ} (hp : Measurable p) (v : E) :
    ∫⁻ y, splitEnn p v y ∂(μ.prod volume) = ∫⁻ x, ENNReal.ofReal (p x) ∂μ := by
  rw [lintegral_prod _ (measurable_splitEnn hp v).aemeasurable]
  simp_rw [lintegral_splitEnn_slice hp v]
  have hmeas_zu : Measurable (Function.uncurry fun (z : E) (u : ℝ) =>
      ENNReal.ofReal (p (z - u • v))) :=
    ENNReal.measurable_ofReal.comp
      (hp.comp (measurable_fst.sub (measurable_snd.smul measurable_const)))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap hmeas_zu.aemeasurable]
  have htrans : ∀ u : ℝ, ∫⁻ z, ENNReal.ofReal (p (z - u • v)) ∂μ =
      ∫⁻ x, ENNReal.ofReal (p x) ∂μ := fun u =>
    lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (p x)) (u • v)
  simp_rw [htrans, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc]
  norm_num only
  rw [mul_comm (∫⁻ x, ENNReal.ofReal (p x) ∂μ), ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

end

private lemma isOpen_liftSet {U : Set E} (hU : IsOpen U) (v : E) : IsOpen (liftSet U v) := by
  have heq : liftSet U v = ⋃ a ∈ Set.Icc (-3 : ℝ) 3, ⋃ b ∈ Set.Icc (-3 : ℝ) 3,
      {y : E × ℝ | y.1 - a • v ∈ U ∧ y.1 - b • v ∈ U ∧ y.2 < b - a} := by
    ext y; simp only [liftSet, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, ha, hb, h1, h2, h3⟩; exact ⟨a, ha, b, hb, h1, h2, h3⟩
    · rintro ⟨a, ha, b, hb, h1, h2, h3⟩; exact ⟨a, b, ha, hb, h1, h2, h3⟩
  rw [heq]
  refine isOpen_biUnion fun a _ => isOpen_biUnion fun b _ => ?_
  have h1 : IsOpen {y : E × ℝ | y.1 - a • v ∈ U} :=
    hU.preimage (continuous_fst.sub continuous_const)
  have h2 : IsOpen {y : E × ℝ | y.1 - b • v ∈ U} :=
    hU.preimage (continuous_fst.sub continuous_const)
  have h3 : IsOpen {y : E × ℝ | y.2 < b - a} :=
    isOpen_Iio.preimage continuous_snd
  exact h1.inter (h2.inter h3)

private lemma convex_liftSet {U : Set E} (hU : Convex ℝ U) (v : E) :
    Convex ℝ (liftSet U v) := by
  rintro ⟨z₁, s₁⟩ hy₁ ⟨z₂, s₂⟩ hy₂ t₁ t₂ ht₁ ht₂ hsum
  obtain ⟨a₁, b₁, ha₁, hb₁, hua₁, hub₁, hs₁⟩ := hy₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hua₂, hub₂, hs₂⟩ := hy₂
  refine ⟨t₁ * a₁ + t₂ * a₂, t₁ * b₁ + t₂ * b₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by nlinarith [ha₁.1, ha₂.1], by nlinarith [ha₁.2, ha₂.2]⟩
  · exact ⟨by nlinarith [hb₁.1, hb₂.1], by nlinarith [hb₁.2, hb₂.2]⟩
  · have heq : (t₁ • z₁ + t₂ • z₂) - (t₁ * a₁ + t₂ * a₂) • v =
        t₁ • (z₁ - a₁ • v) + t₂ • (z₂ - a₂ • v) := by
      simp only [smul_sub, add_smul, mul_smul]
      abel
    change (t₁ • z₁ + t₂ • z₂) - (t₁ * a₁ + t₂ * a₂) • v ∈ U
    rw [heq]
    exact hU hua₁ hua₂ ht₁ ht₂ hsum
  · have heq : (t₁ • z₁ + t₂ • z₂) - (t₁ * b₁ + t₂ * b₂) • v =
        t₁ • (z₁ - b₁ • v) + t₂ • (z₂ - b₂ • v) := by
      simp only [smul_sub, add_smul, mul_smul]
      abel
    change (t₁ • z₁ + t₂ • z₂) - (t₁ * b₁ + t₂ * b₂) • v ∈ U
    rw [heq]
    exact hU hub₁ hub₂ ht₁ ht₂ hsum
  · change t₁ * s₁ + t₂ * s₂ < (t₁ * b₁ + t₂ * b₂) - (t₁ * a₁ + t₂ * a₂)
    rcases lt_or_eq_of_le ht₁ with h | h <;> nlinarith

private lemma pullback_liftSet {U : Set E} (hU : Convex ℝ U) {v z : E} {β : ℝ}
    (hmem : (z, β) ∈ liftSet U v) (hβ : 2 ≤ β) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ z + e • v ∈ U := by
  obtain ⟨a, b, ha, hb, hua, hub, hlt⟩ := hmem
  have hba : 2 < b - a := lt_of_le_of_lt hβ hlt
  have hba_pos : 0 < b - a := by linarith
  by_cases ha1 : a < -1
  · refine ⟨1, Or.inl rfl, ?_⟩
    have hb1 : -1 < b := by linarith [ha.1]
    let t : ℝ := (-1 - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hba_pos.le
    have ht1 : 0 ≤ 1 - t := by
      dsimp [t]
      rw [sub_nonneg, div_le_one hba_pos]
      linarith
    have hcomb : (1 - t) • (z - a • v) + t • (z - b • v) = z + (1 : ℝ) • v := by
      have hcoeff : (1 - t) * a + t * b = -1 := by
        dsimp [t]; field_simp [hba_pos.ne']; try ring
      have hsum : (1 - t) + t = 1 := by ring
      calc (1 - t) • (z - a • v) + t • (z - b • v)
          = ((1 - t) + t) • z - ((1 - t) * a + t * b) • v := by
            simp only [smul_sub, add_smul, mul_smul]; abel
        _ = z + (1 : ℝ) • v := by rw [hsum, hcoeff, one_smul, neg_smul, sub_neg_eq_add]
    rw [← hcomb]
    exact hU hua hub ht1 ht0 (by ring)
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have ha1' : a < 1 := by linarith [hb.2]
    have hb1' : 1 < b := by linarith
    let t : ℝ := (1 - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hba_pos.le
    have ht1 : 0 ≤ 1 - t := by
      dsimp [t]
      rw [sub_nonneg, div_le_one hba_pos]
      linarith
    have hcomb : (1 - t) • (z - a • v) + t • (z - b • v) = z + (-1 : ℝ) • v := by
      have hcoeff : (1 - t) * a + t * b = 1 := by
        dsimp [t]; field_simp [hba_pos.ne']; try ring
      have hsum : (1 - t) + t = 1 := by ring
      calc (1 - t) • (z - a • v) + t • (z - b • v)
          = ((1 - t) + t) • z - ((1 - t) * a + t * b) • v := by
            simp only [smul_sub, add_smul, mul_smul]; abel
        _ = z + (-1 : ℝ) • v := by rw [hsum, hcoeff, one_smul, neg_smul, sub_eq_add_neg]
    rw [← hcomb]
    exact hU hua hub ht1 ht0 (by ring)

private lemma exists_gap_of_lt_volume {S : Set ℝ} (hS : S ⊆ Set.Icc (-3 : ℝ) 3)
    {s : ℝ} (hs0 : 0 < s) (hs : s < (volume S).toReal) :
    ∃ a ∈ S, ∃ b ∈ S, s < b - a := by
  by_contra hnot
  push Not at hnot
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty, ENNReal.toReal_zero] at hs
    linarith
  have hBddAbove : BddAbove S := ⟨3, fun x hx => (hS hx).2⟩
  have hBddBelow : BddBelow S := ⟨-3, fun x hx => (hS hx).1⟩
  have hdiff : sSup S - sInf S ≤ s := by
    have h1 : ∀ a ∈ S, sSup S - s ≤ a := by
      intro a ha
      have hsup : sSup S ≤ a + s := csSup_le hSne fun b hb => by linarith [hnot a ha b hb]
      linarith
    have hinf : sSup S - s ≤ sInf S := le_csInf hSne h1
    linarith
  have hsub : S ⊆ Set.Icc (sInf S) (sSup S) := fun x hx =>
    ⟨csInf_le hBddBelow hx, le_csSup hBddAbove hx⟩
  have hvol_le : volume S ≤ ENNReal.ofReal s := by
    calc volume S ≤ volume (Set.Icc (sInf S) (sSup S)) := measure_mono hsub
      _ = ENNReal.ofReal (sSup S - sInf S) := Real.volume_Icc
      _ ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal hdiff
  have hvol_fin : volume S ≠ ∞ := by
    have hle : volume S ≤ volume (Set.Icc (-3 : ℝ) 3) := measure_mono hS
    rw [Real.volume_Icc] at hle
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have htoReal : (volume S).toReal ≤ s := by
    have := (ENNReal.toReal_le_toReal hvol_fin ENNReal.ofReal_lt_top.ne).mpr hvol_le
    rwa [ENNReal.toReal_ofReal hs0.le] at this
  linarith

section
variable [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

private lemma goodDensity_split {μ : Measure E} [SigmaFinite μ] [Measure.IsAddRightInvariant μ]
    {U : Set E} {p : E → ℝ} (hp : GoodDensity μ U p) (v : E) :
    GoodDensity (μ.prod volume) (liftSet U v) (split p v) := by
  obtain ⟨M, hM0, hM⟩ := hp.bdd_p
  obtain ⟨R, hR0, hR⟩ := hp.supp_rad
  refine
    { open_U := isOpen_liftSet hp.open_U v
      convex_U := convex_liftSet hp.convex_U v
      measurable_p := measurable_split hp.measurable_p v
      nonneg_p := split_nonneg p v
      bdd_p := ⟨M / 6, by positivity, split_le_of_bdd hM0 hM v⟩
      supp_rad := ?_
      mass_one := ?_
      ae_supp_U := ?_ }
  · refine ⟨max (R + 3 * ‖v‖) 6, by positivity, fun y hy => ?_⟩
    have hy_enn : 0 < splitEnn p v y := by
      rw [← ofReal_split_eq_splitEnn hM0 hM v y]
      exact ENNReal.ofReal_pos.mpr hy
    have hy2 : y.2 ∈ Set.Ioo (0 : ℝ) 6 := by
      by_contra hnot
      simp [splitEnn, hnot] at hy_enn
    have hex_h : ∃ h ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal y.2 ≤ levelLen p v y.1 h := by
      by_contra hnone
      push Not at hnone
      have h0 : ∫⁻ h in Set.Ioi (0 : ℝ),
          Set.indicator {h : ℝ | ENNReal.ofReal y.2 ≤ levelLen p v y.1 h} (fun _ => (1 : ℝ≥0∞)) h = 0 := by
        rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0)]
        · simp
        · intro h hh
          have hnot : ¬ (ENNReal.ofReal y.2 ≤ levelLen p v y.1 h) := not_le.mpr (hnone h hh)
          simp [hnot]
      simp [splitEnn, hy2, h0] at hy_enn
    obtain ⟨h, hh0, hle⟩ := hex_h
    have hlen_pos : 0 < levelLen p v y.1 h := (ENNReal.ofReal_pos.mpr hy2.1).trans_le hle
    have hex_u : ∃ u ∈ Set.Icc (-3 : ℝ) 3, h ≤ p (y.1 - u • v) := by
      by_contra hnone
      push Not at hnone
      have h0 : levelLen p v y.1 h = 0 := by
        unfold levelLen
        rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 0)]
        · simp
        · intro u hu
          have hnot : ¬ (h ≤ p (y.1 - u • v)) := not_le.mpr (hnone u hu)
          simp [hnot]
      exact hlen_pos.ne' h0
    obtain ⟨u, hu, hpu⟩ := hex_u
    have hnorm_sub : ‖y.1 - u • v‖ ≤ R := hR _ (lt_of_lt_of_le hh0 hpu)
    have habs_u : |u| ≤ 3 := abs_le.mpr ⟨hu.1, hu.2⟩
    have hnorm_z : ‖y.1‖ ≤ R + 3 * ‖v‖ := by
      calc ‖y.1‖ = ‖(y.1 - u • v) + u • v‖ := by rw [sub_add_cancel]
        _ ≤ ‖y.1 - u • v‖ + ‖u • v‖ := norm_add_le _ _
        _ = ‖y.1 - u • v‖ + |u| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ R + 3 * ‖v‖ := by nlinarith [norm_nonneg v]
    have hnorm_s : ‖y.2‖ ≤ 6 := by
      rw [Real.norm_eq_abs, abs_of_pos hy2.1]; exact hy2.2.le
    rw [Prod.norm_def]
    exact max_le (hnorm_z.trans (le_max_left _ _)) (hnorm_s.trans (le_max_right _ _))
  · simp_rw [ofReal_split_eq_splitEnn hM0 hM v]
    rw [lintegral_splitEnn hp.measurable_p v, hp.mass_one]
  · have hmeas_p : MeasurableSet {y : E × ℝ | 0 < split p v y → y ∈ liftSet U v} := by
      have h1 : MeasurableSet {y : E × ℝ | 0 < split p v y} :=
        measurableSet_lt measurable_const (measurable_split hp.measurable_p v)
      have h2 : MeasurableSet (liftSet U v) := (isOpen_liftSet hp.open_U v).measurableSet
      have heq : {y : E × ℝ | 0 < split p v y → y ∈ liftSet U v} =
          {y : E × ℝ | 0 < split p v y}ᶜ ∪ liftSet U v := by
        ext y; simp [imp_iff_not_or]
      rw [heq]
      exact h1.compl.union h2
    rw [Measure.ae_prod_iff_ae_ae hmeas_p]
    let N : Set E := {x : E | 0 < p x ∧ x ∉ U}
    have hN_meas : MeasurableSet N :=
      (measurableSet_lt measurable_const hp.measurable_p).inter hp.open_U.measurableSet.compl
    have hN_zero : μ N = 0 := by
      have hcompl : N = {x : E | ¬ (0 < p x → x ∈ U)} := by
        ext x; simp [N]
      rw [hcompl]
      exact MeasureTheory.ae_iff.mp hp.ae_supp_U
    have hbad_zero : ∫⁻ z, (∫⁻ u in Set.Icc (-3 : ℝ) 3,
        N.indicator (fun _ => (1 : ℝ≥0∞)) (z - u • v)) ∂μ = 0 := by
      have hmeas_zu : Measurable (Function.uncurry fun (z : E) (u : ℝ) =>
          N.indicator (fun _ => (1 : ℝ≥0∞)) (z - u • v)) :=
        (measurable_const.indicator hN_meas).comp
          (measurable_fst.sub (measurable_snd.smul measurable_const))
      rw [lintegral_lintegral_swap hmeas_zu.aemeasurable]
      have hinner0 : ∀ u : ℝ, ∫⁻ z, N.indicator (fun _ => (1 : ℝ≥0∞)) (z - u • v) ∂μ = 0 := by
        intro u
        rw [lintegral_sub_right_eq_self (fun x => N.indicator (fun _ => (1 : ℝ≥0∞)) x) (u • v),
          lintegral_indicator hN_meas, lintegral_one, Measure.restrict_apply MeasurableSet.univ,
          Set.univ_inter, hN_zero]
      simp [hinner0]
    have hmeas_bad : Measurable (fun z : E =>
        ∫⁻ u in Set.Icc (-3 : ℝ) 3, N.indicator (fun _ => (1 : ℝ≥0∞)) (z - u • v)) :=
      ((measurable_const.indicator hN_meas).comp
        (measurable_fst.sub (measurable_snd.smul measurable_const))).lintegral_prod_right'
    have hae_z : ∀ᵐ z ∂μ,
        ∫⁻ u in Set.Icc (-3 : ℝ) 3, N.indicator (fun _ => (1 : ℝ≥0∞)) (z - u • v) = 0 :=
      (lintegral_eq_zero_iff hmeas_bad).mp hbad_zero
    filter_upwards [hae_z] with z hz
    let Iz : Set ℝ := {u : ℝ | u ∈ Set.Icc (-3 : ℝ) 3 ∧ z - u • v ∈ U}
    let ℓz : ℝ := (volume Iz).toReal
    have hne_ae : ∀ᵐ s : ℝ ∂volume, s ≠ ℓz := by
      rw [ae_iff]
      have heq : {s : ℝ | ¬ s ≠ ℓz} = {ℓz} := by ext s; simp
      rw [heq, measure_singleton]
    filter_upwards [hne_ae] with s hs_ne hs_pos
    have hs_enn : 0 < splitEnn p v (z, s) := by
      rw [← ofReal_split_eq_splitEnn hM0 hM v (z, s)]
      exact ENNReal.ofReal_pos.mpr hs_pos
    have hs_mem : s ∈ Set.Ioo (0 : ℝ) 6 := by
      by_contra hnot
      simp [splitEnn, hnot] at hs_enn
    have hex_h : ∃ h ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal s ≤ levelLen p v z h := by
      by_contra hnone
      push Not at hnone
      have h0 : ∫⁻ h in Set.Ioi (0 : ℝ),
          Set.indicator {h : ℝ | ENNReal.ofReal s ≤ levelLen p v z h} (fun _ => (1 : ℝ≥0∞)) h = 0 := by
        rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0)]
        · simp
        · intro h hh
          have hnot : ¬ (ENNReal.ofReal s ≤ levelLen p v z h) := not_le.mpr (hnone h hh)
          simp [hnot]
      simp [splitEnn, hs_mem, h0] at hs_enn
    obtain ⟨h, hh0, hle⟩ := hex_h
    have hIz_meas : MeasurableSet Iz :=
      measurableSet_Icc.inter (hp.open_U.measurableSet.preimage
        (measurable_const.sub (measurable_id.smul measurable_const)))
    have hlen_le : levelLen p v z h ≤ volume Iz := by
      have hpt : ∀ u ∈ Set.Icc (-3 : ℝ) 3,
          Set.indicator {u' : ℝ | h ≤ p (z - u' • v)} (fun _ => (1 : ℝ≥0∞)) u ≤
          Iz.indicator (fun _ => (1 : ℝ≥0∞)) u + N.indicator (fun _ => (1 : ℝ≥0∞)) (z - u • v) := by
        intro u hu
        by_cases hpu : h ≤ p (z - u • v)
        · have hpos_u : 0 < p (z - u • v) := lt_of_lt_of_le hh0 hpu
          by_cases huU : z - u • v ∈ U
          · have huIz : u ∈ Iz := ⟨hu, huU⟩
            simp [hpu, huIz]
          · have huN : z - u • v ∈ N := ⟨hpos_u, huU⟩
            simp [hpu, huN]
        · simp [hpu]
      calc levelLen p v z h
          ≤ ∫⁻ u in Set.Icc (-3 : ℝ) 3,
              (Iz.indicator (fun _ => (1 : ℝ≥0∞)) u +
                N.indicator (fun _ => (1 : ℝ≥0∞)) (z - u • v)) :=
            setLIntegral_mono' measurableSet_Icc hpt
        _ = (∫⁻ u in Set.Icc (-3 : ℝ) 3, Iz.indicator (fun _ => (1 : ℝ≥0∞)) u) +
            (∫⁻ u in Set.Icc (-3 : ℝ) 3, N.indicator (fun _ => (1 : ℝ≥0∞)) (z - u • v)) :=
            lintegral_add_left (measurable_const.indicator hIz_meas) _
        _ = volume Iz := by
            rw [hz, add_zero, setLIntegral_indicator hIz_meas, lintegral_one,
              Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
            have hinter : Iz ∩ Set.Icc (-3 : ℝ) 3 = Iz :=
              Set.inter_eq_left.mpr fun u hu => hu.1
            rw [hinter]
    have hvol_fin : volume Iz ≠ ∞ := by
      have hle' : volume Iz ≤ volume (Set.Icc (-3 : ℝ) 3) := measure_mono fun u hu => hu.1
      rw [Real.volume_Icc] at hle'
      exact (hle'.trans_lt ENNReal.ofReal_lt_top).ne
    have hs_le_ℓ : s ≤ ℓz := by
      have := (ENNReal.toReal_le_toReal ENNReal.ofReal_lt_top.ne hvol_fin).mpr (hle.trans hlen_le)
      rwa [ENNReal.toReal_ofReal hs_mem.1.le] at this
    have hs_lt_ℓ : s < ℓz := lt_of_le_of_ne hs_le_ℓ hs_ne
    obtain ⟨a, ha, b, hb, hgap⟩ := exists_gap_of_lt_volume (fun u hu => hu.1) hs_mem.1 hs_lt_ℓ
    exact ⟨a, b, ha.1, hb.1, ha.2, hb.2, hgap⟩

/- ### Part 4: L¹-translation contraction and exact mean of `split` -/

private lemma integral_abs_sub_eq_two_sub_two_min {μ : Measure E} [Measure.IsAddRightInvariant μ]
    {U : Set E} {p : E → ℝ} (hp : GoodDensity μ U p) (h : E) :
    ∫ x, |p x - p (x - h)| ∂μ = 2 - 2 * ∫ x, min (p x) (p (x - h)) ∂μ := by
  have hp_int : Integrable p μ := hp.integrable_p
  have hph_int : Integrable (fun x => p (x - h)) μ := hp_int.comp_sub_right h
  have hmin_int : Integrable (fun x => min (p x) (p (x - h))) μ :=
    hp_int.mono' (hp.measurable_p.min (hp.measurable_p.comp (measurable_id.sub measurable_const))).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hp.nonneg_p x) (hp.nonneg_p (x - h)))]
        exact min_le_left _ _)
  have hpt : ∀ x : E, |p x - p (x - h)| = (p x + p (x - h)) - 2 * min (p x) (p (x - h)) := by
    intro x
    rcases le_total (p x) (p (x - h)) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), min_eq_left hle]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), min_eq_right hle]; ring
  simp_rw [hpt]
  have h1 : Integrable (fun x => p x + p (x - h)) μ := hp_int.add hph_int
  have h2 : Integrable (fun x => 2 * min (p x) (p (x - h))) μ := hmin_int.const_mul 2
  rw [integral_sub h1 h2,
    integral_add hp_int hph_int, integral_const_mul,
    integral_sub_right_eq_self p h, hp.integral_p]
  ring

private lemma measurable_shift_L1 {μ : Measure E} [SigmaFinite μ] [Measure.IsAddRightInvariant μ]
    {U : Set E} {p : E → ℝ} (hp : GoodDensity μ U p) (v : E) :
    Measurable (fun t : ℝ => ∫ x, |p x - p (x - t • v)| ∂μ) := by
  have hmeas_tx : Measurable (Function.uncurry fun (t : ℝ) (x : E) =>
      ENNReal.ofReal |p x - p (x - t • v)|) :=
    ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((hp.measurable_p.comp measurable_snd).sub
        (hp.measurable_p.comp (measurable_snd.sub (measurable_fst.smul measurable_const)))))
  have hmeas_enn : Measurable (fun t : ℝ => ∫⁻ x, ENNReal.ofReal |p x - p (x - t • v)| ∂μ) :=
    hmeas_tx.lintegral_prod_right'
  refine measurable_of_eq (ENNReal.measurable_toReal.comp hmeas_enn) fun t => ?_
  have hint : Integrable (fun x => |p x - p (x - t • v)|) μ :=
    (hp.integrable_p.sub (hp.integrable_p.comp_sub_right (t • v))).abs
  dsimp only [Function.comp_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)]

private lemma shift_L1_le_two {μ : Measure E} [Measure.IsAddRightInvariant μ]
    {U : Set E} {p : E → ℝ} (hp : GoodDensity μ U p) (h : E) :
    ∫ x, |p x - p (x - h)| ∂μ ≤ 2 := by
  have hmin_nn : 0 ≤ ∫ x, min (p x) (p (x - h)) ∂μ :=
    integral_nonneg fun x => le_min (hp.nonneg_p x) (hp.nonneg_p (x - h))
  linarith [integral_abs_sub_eq_two_sub_two_min hp h]

omit [SecondCountableTopology E] in
private lemma shift_L1_even {μ : Measure E} [Measure.IsAddRightInvariant μ]
    (p : E → ℝ) (v : E) (t : ℝ) :
    ∫ x, |p x - p (x - (-t) • v)| ∂μ = ∫ x, |p x - p (x - t • v)| ∂μ := by
  rw [← integral_sub_right_eq_self (fun x => |p x - p (x - (-t) • v)|) (t • v)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [neg_smul, sub_neg_eq_add, sub_add_cancel, abs_sub_comm]

private lemma loss_split_le {μ : Measure E} [SigmaFinite μ] [Measure.IsAddRightInvariant μ]
    {U : Set E} {p : E → ℝ} (hp : GoodDensity μ U p) (v w : E) :
    loss (μ.prod volume) (split p v) (w, 0) ≤ loss μ p w := by
  have hq : GoodDensity (μ.prod volume) (liftSet U v) (split p v) := goodDensity_split hp v
  obtain ⟨M, hM0, hM⟩ := hp.bdd_p
  have hpt_L1 : ∀ h : E,
      ∫ y, |split p v y - split p v (y - (h, 0))| ∂(μ.prod volume) ≤
        ∫ x, |p x - p (x - h)| ∂μ := by
    intro h
    let r : E → ℝ := fun x => min (p x) (p (x - h))
    have hr_meas : Measurable r :=
      hp.measurable_p.min (hp.measurable_p.comp (measurable_id.sub measurable_const))
    have hr_nn : ∀ x, 0 ≤ r x := fun x => le_min (hp.nonneg_p x) (hp.nonneg_p (x - h))
    have hr_bdd : ∀ x, r x ≤ M := fun x => (min_le_left _ _).trans (hM x)
    have hr_le_min : ∀ y, split r v y ≤ min (split p v y) (split p v (y - (h, 0))) := by
      intro y
      refine le_min (split_mono hM0 hM (fun x => min_le_left _ _) v y) ?_
      rw [← split_translate p v h y]
      exact split_mono hM0 (fun x => hM (x - h)) (fun x => min_le_right _ _) v y
    have hmin_p_int : Integrable r μ :=
      hp.integrable_p.mono' hr_meas.aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hr_nn x)]; exact min_le_left _ _)
    have hmin_q_int : Integrable (fun y => min (split p v y) (split p v (y - (h, 0))))
        (μ.prod volume) :=
      hq.integrable_p.mono'
        (hq.measurable_p.min (hq.measurable_p.comp (measurable_id.sub measurable_const))).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hq.nonneg_p y) (hq.nonneg_p _))]
          exact min_le_left _ _)
    have hmin_le : ∫ x, r x ∂μ ≤ ∫ y, min (split p v y) (split p v (y - (h, 0))) ∂(μ.prod volume) := by
      rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun y => le_min (hq.nonneg_p y) (hq.nonneg_p _))]
      rw [ofReal_integral_eq_lintegral_ofReal hmin_p_int (ae_of_all _ hr_nn),
        ofReal_integral_eq_lintegral_ofReal hmin_q_int
          (ae_of_all _ fun y => le_min (hq.nonneg_p y) (hq.nonneg_p _))]
      rw [← lintegral_splitEnn hr_meas v]
      refine lintegral_mono fun y => ?_
      rw [← ofReal_split_eq_splitEnn hM0 hr_bdd v y]
      exact ENNReal.ofReal_le_ofReal (hr_le_min y)
    rw [integral_abs_sub_eq_two_sub_two_min hq (h, 0), integral_abs_sub_eq_two_sub_two_min hp h]
    linarith
  unfold loss
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hint_q : IntervalIntegrable (fun t : ℝ => (6 - t) *
      ∫ y, |split p v y - split p v (y - t • (w, (0 : ℝ)))| ∂(μ.prod volume)) volume 0 6 := by
    have hfin : volume (Set.Ioc (0 : ℝ) 6) ≠ ∞ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne
    have hmeas_q : Measurable (fun t : ℝ => (6 - t) *
        ∫ y, |split p v y - split p v (y - t • (w, (0 : ℝ)))| ∂(μ.prod volume)) :=
      (measurable_const.sub measurable_id).mul (measurable_shift_L1 hq (w, 0))
    refine ⟨?_, ?_⟩
    · refine (integrableOn_const hfin (C := (12 : ℝ))).mono' hmeas_q.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [ht.2]) (integral_nonneg fun _ => abs_nonneg _))]
      nlinarith [ht.1, ht.2, shift_L1_le_two hq (t • (w, (0 : ℝ))),
        show 0 ≤ ∫ y, |split p v y - split p v (y - t • (w, (0 : ℝ)))| ∂(μ.prod volume) from
          integral_nonneg fun _ => abs_nonneg _]
    · rw [Set.Ioc_eq_empty (by norm_num : ¬ (6 : ℝ) < 0)]
      exact integrableOn_empty
  have hint_p : IntervalIntegrable (fun t : ℝ => (6 - t) *
      ∫ x, |p x - p (x - t • w)| ∂μ) volume 0 6 := by
    have hfin : volume (Set.Ioc (0 : ℝ) 6) ≠ ∞ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne
    have hmeas_p : Measurable (fun t : ℝ => (6 - t) *
        ∫ x, |p x - p (x - t • w)| ∂μ) :=
      (measurable_const.sub measurable_id).mul (measurable_shift_L1 hp w)
    refine ⟨?_, ?_⟩
    · refine (integrableOn_const hfin (C := (12 : ℝ))).mono' hmeas_p.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [ht.2]) (integral_nonneg fun _ => abs_nonneg _))]
      nlinarith [ht.1, ht.2, shift_L1_le_two hp (t • w),
        show 0 ≤ ∫ x, |p x - p (x - t • w)| ∂μ from integral_nonneg fun _ => abs_nonneg _]
    · rw [Set.Ioc_eq_empty (by norm_num : ¬ (6 : ℝ) < 0)]
      exact integrableOn_empty
  refine intervalIntegral.integral_mono_on (by norm_num) hint_q hint_p fun t ht => ?_
  refine mul_le_mul_of_nonneg_left ?_ (by linarith [ht.2])
  simpa only [Prod.smul_mk, smul_zero] using hpt_L1 (t • w)

private lemma mean_split_fst [CompleteSpace E] {μ : Measure E} [SigmaFinite μ] [Measure.IsAddRightInvariant μ]
    {U : Set E} {p : E → ℝ} (hp : GoodDensity μ U p) (v : E) :
    ∫ y, split p v y • y.1 ∂(μ.prod volume) = ∫ x, p x • x ∂μ := by
  have hq : GoodDensity (μ.prod volume) (liftSet U v) (split p v) := goodDensity_split hp v
  obtain ⟨M, hM0, hM⟩ := hp.bdd_p
  obtain ⟨R, hR0, hR⟩ := hp.supp_rad
  have hint_fst : Integrable (fun y : E × ℝ => split p v y • y.1) (μ.prod volume) := by
    have hc := (ContinuousLinearMap.fst ℝ E ℝ).integrable_comp hq.integrable_smul
    refine hc.congr (ae_of_all _ fun y => ?_)
    simp
  rw [integral_prod _ hint_fst]
  have hslice_int : ∀ z : E, ∫ s : ℝ, split p v (z, s) =
      (1 / 6 : ℝ) * ∫ u in Set.Icc (-3 : ℝ) 3, p (z - u • v) := by
    intro z
    have h_s_int : Integrable (fun s : ℝ => split p v (z, s)) volume := by
      have hfin : volume (Set.Ioo (0 : ℝ) 6) ≠ ∞ := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne
      have hsupp : Integrable ((Set.Ioo (0 : ℝ) 6).indicator (fun _ => M / 6)) volume :=
        (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const hfin)
      refine hsupp.mono' ((measurable_split hp.measurable_p v).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ fun s => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (split_nonneg p v (z, s))]
      by_cases hs : s ∈ Set.Ioo (0 : ℝ) 6
      · rw [Set.indicator_of_mem hs]; exact split_le_of_bdd hM0 hM v (z, s)
      · rw [Set.indicator_of_notMem hs]; simp [split, splitEnn, hs]
    have h_u_int : IntegrableOn (fun u : ℝ => p (z - u • v)) (Set.Icc (-3 : ℝ) 3) volume := by
      have hfin : volume (Set.Icc (-3 : ℝ) 3) ≠ ∞ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne
      refine (integrableOn_const hfin (C := M)).mono'
        (hp.measurable_p.comp (measurable_const.sub (measurable_id.smul measurable_const))).aestronglyMeasurable
        (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg_p _)]
      exact hM _
    have hnn1 : 0 ≤ ∫ s : ℝ, split p v (z, s) := integral_nonneg fun s => split_nonneg p v (z, s)
    have hnn2 : 0 ≤ (1 / 6 : ℝ) * ∫ u in Set.Icc (-3 : ℝ) 3, p (z - u • v) :=
      mul_nonneg (by norm_num) (integral_nonneg fun u => hp.nonneg_p _)
    rw [← ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2,
      ofReal_integral_eq_lintegral_ofReal h_s_int (ae_of_all _ fun s => split_nonneg p v (z, s)),
      ENNReal.ofReal_mul (by norm_num),
      ofReal_integral_eq_lintegral_ofReal h_u_int (ae_of_all _ fun u => hp.nonneg_p _)]
    simp_rw [ofReal_split_eq_splitEnn hM0 hM v]
    exact lintegral_splitEnn_slice hp.measurable_p v z
  have hstep1 : ∀ z : E, (∫ s : ℝ, split p v (z, s) • z) =
      (1 / 6 : ℝ) • ∫ u in Set.Icc (-3 : ℝ) 3, p (z - u • v) • z := by
    intro z
    rw [integral_smul_const, hslice_int z, integral_smul_const, mul_smul]
  simp_rw [hstep1]
  rw [integral_smul]
  have hint_zu : Integrable (Function.uncurry fun (z : E) (u : ℝ) => p (z - u • v) • z)
      (μ.prod (volume.restrict (Set.Icc (-3 : ℝ) 3))) := by
    have hmeas : Measurable (fun zu : E × ℝ => p (zu.1 - zu.2 • v) • zu.1) :=
      (hp.measurable_p.comp (measurable_fst.sub (measurable_snd.smul measurable_const))).smul measurable_fst
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hle : ∫⁻ zu : E × ℝ, ‖p (zu.1 - zu.2 • v) • zu.1‖ₑ
          ∂(μ.prod (volume.restrict (Set.Icc (-3 : ℝ) 3))) ≤
        ∫⁻ zu : E × ℝ, ENNReal.ofReal ((R + 3 * ‖v‖) * p (zu.1 - zu.2 • v))
          ∂(μ.prod (volume.restrict (Set.Icc (-3 : ℝ) 3))) := by
      refine lintegral_mono_ae ?_
      have hae_u : ∀ᵐ zu : E × ℝ ∂(μ.prod (volume.restrict (Set.Icc (-3 : ℝ) 3))),
          zu.2 ∈ Set.Icc (-3 : ℝ) 3 := by
        rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)]
        exact ae_of_all _ fun _ => ae_restrict_mem measurableSet_Icc
      filter_upwards [hae_u] with zu hzu
      rw [← ofReal_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg_p _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_lt_of_le (hp.nonneg_p (zu.1 - zu.2 • v)) with h0 | hpos
      · rw [← h0]; simp
      · have hsub : ‖zu.1 - zu.2 • v‖ ≤ R := hR _ hpos
        have habs : |zu.2| ≤ 3 := abs_le.mpr ⟨hzu.1, hzu.2⟩
        have hnz : ‖zu.1‖ ≤ R + 3 * ‖v‖ := by
          calc ‖zu.1‖ = ‖(zu.1 - zu.2 • v) + zu.2 • v‖ := by rw [sub_add_cancel]
            _ ≤ ‖zu.1 - zu.2 • v‖ + ‖zu.2 • v‖ := norm_add_le _ _
            _ = ‖zu.1 - zu.2 • v‖ + |zu.2| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ R + 3 * ‖v‖ := by nlinarith [norm_nonneg v]
        nlinarith [hp.nonneg_p (zu.1 - zu.2 • v)]
    refine hle.trans_lt ?_
    have hmeas_b : Measurable (fun zu : E × ℝ =>
        ENNReal.ofReal ((R + 3 * ‖v‖) * p (zu.1 - zu.2 • v))) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.mul (hp.measurable_p.comp (measurable_fst.sub (measurable_snd.smul measurable_const))))
    rw [lintegral_prod_symm _ hmeas_b.aemeasurable]
    have hinner : ∀ u : ℝ, ∫⁻ z, ENNReal.ofReal ((R + 3 * ‖v‖) * p (z - u • v)) ∂μ =
        ENNReal.ofReal (R + 3 * ‖v‖) := by
      intro u
      simp_rw [ENNReal.ofReal_mul (show 0 ≤ R + 3 * ‖v‖ by positivity)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (p x)) (u • v),
        hp.mass_one, mul_one]
    simp_rw [hinner, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [integral_integral_swap hint_zu]
  have hshift_z : ∀ u : ℝ, ∫ z, p (z - u • v) • z ∂μ = (∫ x, p x • x ∂μ) + u • v := by
    intro u
    rw [← integral_add_right_eq_self (fun z => p (z - u • v) • z) (u • v)]
    have hpt : (fun x : E => p (x + u • v - u • v) • (x + u • v)) =
        fun x : E => p x • x + p x • (u • v) := by
      funext x; rw [add_sub_cancel_right, smul_add]
    rw [hpt, integral_add hp.integrable_smul (hp.integrable_p.smul_const (u • v)),
      integral_smul_const, hp.integral_p, one_smul]
  simp_rw [hshift_z]
  have hfin : volume (Set.Icc (-3 : ℝ) 3) ≠ ∞ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne
  have hint_c : IntegrableOn (fun _ : ℝ => ∫ x, p x • x ∂μ) (Set.Icc (-3 : ℝ) 3) volume :=
    integrableOn_const hfin
  have hint_u : IntegrableOn (fun u : ℝ => u • v) (Set.Icc (-3 : ℝ) 3) volume :=
    (continuous_id.integrableOn_Icc (a := (-3 : ℝ)) (b := 3) (μ := volume)).smul_const v
  rw [integral_add hint_c hint_u,
    setIntegral_const, integral_smul_const, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3), integral_id_eq]
  rw [measureReal_def, Real.volume_Icc]
  norm_num only
  rw [ENNReal.toReal_ofReal (by norm_num), zero_smul, add_zero, smul_smul,
    show (1 / 6 : ℝ) * 6 = 1 by norm_num, one_smul]

private lemma mean_split_snd {μ : Measure E} [SigmaFinite μ] [Measure.IsAddRightInvariant μ]
    {U : Set E} {p : E → ℝ} (hp : GoodDensity μ U p) (v : E) :
    ∫ y, split p v y * y.2 ∂(μ.prod volume) = 3 - loss μ p v := by
  have hq : GoodDensity (μ.prod volume) (liftSet U v) (split p v) := goodDensity_split hp v
  obtain ⟨M, hM0, hM⟩ := hp.bdd_p
  have hint_snd : Integrable (fun y : E × ℝ => split p v y * y.2) (μ.prod volume) := by
    have hc := (ContinuousLinearMap.snd ℝ E ℝ).integrable_comp hq.integrable_smul
    refine hc.congr (ae_of_all _ fun y => ?_)
    simp [smul_eq_mul]
  have hnn_snd : ∀ y : E × ℝ, 0 ≤ split p v y * y.2 := by
    intro y
    by_cases hy : y.2 ∈ Set.Ioo (0 : ℝ) 6
    · exact mul_nonneg (split_nonneg p v y) hy.1.le
    · simp [split, splitEnn, hy]
  let g : ℝ → ℝ := fun t => ∫ x, |p x - p (x - t • v)| ∂μ
  have hg_meas : Measurable g := measurable_shift_L1 hp v
  have hg_nn : ∀ t, 0 ≤ g t := fun t => integral_nonneg fun _ => abs_nonneg _
  have hg_bdd : ∀ t, g t ≤ 2 := fun t => shift_L1_le_two hp (t • v)
  have hg_even : ∀ t, g (-t) = g t := fun t => shift_L1_even p v t
  have hloss_le3 : loss μ p v ≤ 3 := by
    unfold loss
    have hint_g : IntervalIntegrable (fun t : ℝ => (6 - t) * g t) volume 0 6 := by
      have hfin : volume (Set.Ioc (0 : ℝ) 6) ≠ ∞ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne
      refine ⟨?_, ?_⟩
      · refine (integrableOn_const hfin (C := (12 : ℝ))).mono'
          ((measurable_const.sub measurable_id).mul hg_meas).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [ht.2]) (hg_nn t))]
        nlinarith [ht.1, ht.2, hg_nn t, hg_bdd t]
      · rw [Set.Ioc_eq_empty (by norm_num : ¬ (6 : ℝ) < 0)]; exact integrableOn_empty
    have hconst_int : IntervalIntegrable (fun t : ℝ => (6 - t) * 2) volume 0 6 :=
      ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 6
    have hle : ∫ t in (0 : ℝ)..6, (6 - t) * g t ≤ ∫ t in (0 : ℝ)..6, (6 - t) * 2 :=
      intervalIntegral.integral_mono_on (by norm_num) hint_g hconst_int fun t ht =>
        mul_le_mul_of_nonneg_left (hg_bdd t) (by linarith [ht.2])
    have hcalc : ∫ t in (0 : ℝ)..6, (6 - t) * 2 = 36 := by
      simp_rw [show ∀ t : ℝ, (6 - t) * 2 = 12 - 2 * t from fun t => by ring]
      have h1 : IntervalIntegrable (fun _ : ℝ => (12 : ℝ)) volume 0 6 :=
        continuous_const.intervalIntegrable 0 6
      have h2 : IntervalIntegrable (fun t : ℝ => (2 : ℝ) * t) volume 0 6 :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 6
      rw [intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
        integral_id_eq]
      norm_num
    linarith
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn_snd) (by linarith)]
  rw [ofReal_integral_eq_lintegral_ofReal hint_snd (ae_of_all _ hnn_snd)]
  have hmeas_ys : Measurable (fun y : E × ℝ => ENNReal.ofReal (split p v y * y.2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_split hp.measurable_p v).mul measurable_snd)
  rw [lintegral_prod _ hmeas_ys.aemeasurable]
  -- Compute the s-integral for each fixed z
  have hslice_s : ∀ z : E,
      ∫⁻ s : ℝ, ENNReal.ofReal (split p v (z, s) * s) =
      ENNReal.ofReal (1 / 12 : ℝ) *
        ∫⁻ u in Set.Icc (-3 : ℝ) 3, ∫⁻ w in Set.Icc (-3 : ℝ) 3,
          ENNReal.ofReal (min (p (z - u • v)) (p (z - w • v))) := by
    intro z
    have hrew : (fun s : ℝ => ENNReal.ofReal (split p v (z, s) * s)) =
        Set.indicator (Set.Ioo (0 : ℝ) 6) (fun s =>
          ENNReal.ofReal (1 / 6 : ℝ) *
            ∫⁻ h in Set.Ioi (0 : ℝ),
              ENNReal.ofReal s *
                Set.indicator {h : ℝ | ENNReal.ofReal s ≤ levelLen p v z h} (fun _ => (1 : ℝ≥0∞)) h) := by
      funext s
      by_cases hs : s ∈ Set.Ioo (0 : ℝ) 6
      · rw [Set.indicator_of_mem hs, ENNReal.ofReal_mul (split_nonneg p v (z, s)),
          ofReal_split_eq_splitEnn hM0 hM v (z, s)]
        unfold splitEnn
        rw [if_pos hs]
        have hmeas_ind : Measurable (fun h : ℝ =>
            Set.indicator {h : ℝ | ENNReal.ofReal s ≤ levelLen p v z h} (fun _ => (1 : ℝ≥0∞)) h) :=
          measurable_const.indicator (measurableSet_le measurable_const
            ((measurable_levelLen hp.measurable_p v).comp (measurable_const.prodMk measurable_id)))
        rw [lintegral_const_mul _ hmeas_ind, mul_assoc, mul_comm _ (ENNReal.ofReal s)]
      · rw [Set.indicator_of_notMem hs]
        simp [split, splitEnn, hs]
    rw [hrew, lintegral_indicator measurableSet_Ioo]
    have hmeas_len : Measurable (fun h : ℝ => levelLen p v z h) :=
      (measurable_levelLen hp.measurable_p v).comp (measurable_const.prodMk measurable_id)
    have hmeas_sh : Measurable (Function.uncurry fun s h : ℝ =>
        ENNReal.ofReal s *
          Set.indicator {h' : ℝ | ENNReal.ofReal s ≤ levelLen p v z h'} (fun _ => (1 : ℝ≥0∞)) h) := by
      have hS : MeasurableSet {q : ℝ × ℝ | ENNReal.ofReal q.1 ≤ levelLen p v z q.2} :=
        measurableSet_le (ENNReal.measurable_ofReal.comp measurable_fst)
          (hmeas_len.comp measurable_snd)
      refine measurable_of_eq ((ENNReal.measurable_ofReal.comp measurable_fst).mul
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS)) fun q => ?_
      by_cases hq : ENNReal.ofReal q.1 ≤ levelLen p v z q.2 <;> simp [Function.uncurry, hq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_lintegral_swap hmeas_sh.aemeasurable]
    have hinner_s : ∀ h : ℝ,
        (∫⁻ s in Set.Ioo (0 : ℝ) 6,
          ENNReal.ofReal s *
            Set.indicator {h' : ℝ | ENNReal.ofReal s ≤ levelLen p v z h'} (fun _ => (1 : ℝ≥0∞)) h) =
        ENNReal.ofReal (1 / 2 : ℝ) * (levelLen p v z h * levelLen p v z h) := by
      intro h
      set L : ℝ := (levelLen p v z h).toReal
      have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
      have hL6 : L ≤ 6 := by
        have hle := levelLen_le_six p v z h
        have := (ENNReal.toReal_le_toReal (levelLen_ne_top p v z h) ENNReal.ofReal_lt_top.ne).mpr hle
        rwa [ENNReal.toReal_ofReal (by norm_num)] at this
      have hLeq : ENNReal.ofReal L = levelLen p v z h :=
        ENNReal.ofReal_toReal (levelLen_ne_top p v z h)
      have hcongr : ∀ s ∈ Set.Ioo (0 : ℝ) 6,
          ENNReal.ofReal s *
            Set.indicator {h' : ℝ | ENNReal.ofReal s ≤ levelLen p v z h'} (fun _ => (1 : ℝ≥0∞)) h =
          ENNReal.ofReal s * Set.indicator {s' : ℝ | s' ≤ L} (fun _ => (1 : ℝ≥0∞)) s := by
        intro s _
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← hLeq]
        by_cases hs : s ≤ L
        · have h1 : ENNReal.ofReal s ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal hs
          simp [hs, h1]
        · have h1 : ¬ (ENNReal.ofReal s ≤ ENNReal.ofReal L) := by
            rw [ENNReal.ofReal_le_ofReal_iff hL0]; exact hs
          simp [hs, h1]
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
        lintegral_Ioo_mul_indicator_le hL0 hL6, ← hLeq,
        ← ENNReal.ofReal_mul hL0, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    simp_rw [hinner_s]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (by norm_num)]
    rw [show (1 / 6 : ℝ) * (1 / 2 : ℝ) = 1 / 12 by norm_num]
    congr 1
    have hsq : ∀ h : ℝ, levelLen p v z h * levelLen p v z h =
        ∫⁻ u in Set.Icc (-3 : ℝ) 3, ∫⁻ w in Set.Icc (-3 : ℝ) 3,
          Set.indicator {h' : ℝ | h' ≤ min (p (z - u • v)) (p (z - w • v))}
            (fun _ => (1 : ℝ≥0∞)) h := by
      intro h
      unfold levelLen
      have hmeas_w : Measurable (fun w : ℝ =>
          Set.indicator {u' : ℝ | h ≤ p (z - u' • v)} (fun _ => (1 : ℝ≥0∞)) w) :=
        measurable_const.indicator (measurableSet_le measurable_const
          (hp.measurable_p.comp (measurable_const.sub (measurable_id.smul measurable_const))))
      have hstep : ∀ u : ℝ,
          Set.indicator {u' : ℝ | h ≤ p (z - u' • v)} (fun _ => (1 : ℝ≥0∞)) u *
            (∫⁻ w in Set.Icc (-3 : ℝ) 3,
              Set.indicator {u' : ℝ | h ≤ p (z - u' • v)} (fun _ => (1 : ℝ≥0∞)) w) =
          ∫⁻ w in Set.Icc (-3 : ℝ) 3,
            Set.indicator {h' : ℝ | h' ≤ min (p (z - u • v)) (p (z - w • v))}
              (fun _ => (1 : ℝ≥0∞)) h := by
        intro u
        rw [← lintegral_const_mul _ hmeas_w]
        refine lintegral_congr fun w => ?_
        by_cases hu : h ≤ p (z - u • v) <;> by_cases hw : h ≤ p (z - w • v)
        · simp [hu, hw]
        · have hnot : ¬ (h ≤ min (p (z - u • v)) (p (z - w • v))) := fun hm => hw (hm.trans (min_le_right _ _))
          simp [hu, hw]
        · have hnot : ¬ (h ≤ min (p (z - u • v)) (p (z - w • v))) := fun hm => hu (hm.trans (min_le_left _ _))
          simp [hu, hw]
        · have hnot : ¬ (h ≤ min (p (z - u • v)) (p (z - w • v))) := fun hm => hu (hm.trans (min_le_left _ _))
          simp [hu, hw]
      rw [← lintegral_mul_const _ hmeas_w]
      exact lintegral_congr hstep
    simp_rw [hsq]
    have hmeas_huw : Measurable (fun q : (ℝ × ℝ) × ℝ =>
        Set.indicator {h' : ℝ | h' ≤ min (p (z - q.1.2 • v)) (p (z - q.2 • v))}
          (fun _ => (1 : ℝ≥0∞)) q.1.1) := by
      have hS : MeasurableSet {q : (ℝ × ℝ) × ℝ |
          q.1.1 ≤ min (p (z - q.1.2 • v)) (p (z - q.2 • v))} :=
        measurableSet_le (measurable_fst.comp measurable_fst)
          ((hp.measurable_p.comp (measurable_const.sub ((measurable_snd.comp measurable_fst).smul measurable_const))).min
            (hp.measurable_p.comp (measurable_const.sub (measurable_snd.smul measurable_const))))
      refine measurable_of_eq ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS) fun q => ?_
      by_cases hq : q.1.1 ≤ min (p (z - q.1.2 • v)) (p (z - q.2 • v)) <;>
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hq, ↓reduceIte]
    rw [lintegral_lintegral_swap hmeas_huw.lintegral_prod_right'.aemeasurable]
    refine lintegral_congr fun u => ?_
    have hmeas_hw : Measurable (Function.uncurry fun h w : ℝ =>
        Set.indicator {h' : ℝ | h' ≤ min (p (z - u • v)) (p (z - w • v))}
          (fun _ => (1 : ℝ≥0∞)) h) := by
      have hS : MeasurableSet {q : ℝ × ℝ | q.1 ≤ min (p (z - u • v)) (p (z - q.2 • v))} :=
        measurableSet_le measurable_fst
          (measurable_const.min (hp.measurable_p.comp
            (measurable_const.sub (measurable_snd.smul measurable_const))))
      refine measurable_of_eq ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS) fun q => ?_
      by_cases hq : q.1 ≤ min (p (z - u • v)) (p (z - q.2 • v)) <;>
        simp only [Function.uncurry, Set.indicator_apply, Set.mem_ofPred_eq, hq, ↓reduceIte]
    rw [lintegral_lintegral_swap hmeas_hw.aemeasurable]
    refine lintegral_congr fun w => ?_
    exact lintegral_Ioi_indicator_le (min (p (z - u • v)) (p (z - w • v)))
  simp_rw [hslice_s]
  have hmeas_zuw : Measurable (fun q : (E × ℝ) × ℝ =>
      ENNReal.ofReal (min (p (q.1.1 - q.1.2 • v)) (p (q.1.1 - q.2 • v)))) :=
    ENNReal.measurable_ofReal.comp
      ((hp.measurable_p.comp ((measurable_fst.comp measurable_fst).sub
        ((measurable_snd.comp measurable_fst).smul measurable_const))).min
      (hp.measurable_p.comp ((measurable_fst.comp measurable_fst).sub
        (measurable_snd.smul measurable_const))))
  have hmeas_zu : Measurable (Function.uncurry fun (z : E) (u : ℝ) =>
      ∫⁻ w in Set.Icc (-3 : ℝ) 3, ENNReal.ofReal (min (p (z - u • v)) (p (z - w • v)))) :=
    hmeas_zuw.lintegral_prod_right'
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap hmeas_zu.aemeasurable]
  have hswap_zw : ∀ u : ℝ,
      (∫⁻ z, (∫⁻ w in Set.Icc (-3 : ℝ) 3,
          ENNReal.ofReal (min (p (z - u • v)) (p (z - w • v)))) ∂μ) =
      ∫⁻ w in Set.Icc (-3 : ℝ) 3, ENNReal.ofReal (1 - (1 / 2 : ℝ) * g (w - u)) := by
    intro u
    have hmeas_zw : Measurable (Function.uncurry fun (z : E) (w : ℝ) =>
        ENNReal.ofReal (min (p (z - u • v)) (p (z - w • v)))) :=
      ENNReal.measurable_ofReal.comp
        ((hp.measurable_p.comp (measurable_fst.sub measurable_const)).min
          (hp.measurable_p.comp (measurable_fst.sub (measurable_snd.smul measurable_const))))
    rw [lintegral_lintegral_swap hmeas_zw.aemeasurable]
    refine lintegral_congr fun w => ?_
    rw [← lintegral_add_right_eq_self (fun z =>
        ENNReal.ofReal (min (p (z - u • v)) (p (z - w • v)))) (u • v)]
    have hpt : ∀ x : E, min (p (x + u • v - u • v)) (p (x + u • v - w • v)) =
        min (p x) (p (x - (w - u) • v)) := fun x => by
      rw [add_sub_cancel_right]
      congr 2
      rw [sub_smul]; abel
    simp_rw [hpt]
    have hmin_int : Integrable (fun x => min (p x) (p (x - (w - u) • v))) μ :=
      hp.integrable_p.mono'
        (hp.measurable_p.min (hp.measurable_p.comp (measurable_id.sub measurable_const))).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hp.nonneg_p x) (hp.nonneg_p _))]
          exact min_le_left _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hmin_int
      (ae_of_all _ fun x => le_min (hp.nonneg_p x) (hp.nonneg_p _))]
    congr 1
    have hrel := integral_abs_sub_eq_two_sub_two_min hp ((w - u) • v)
    dsimp [g]
    linarith
  simp_rw [hswap_zw]
  have hinner_w : ∀ u : ℝ,
      (∫⁻ w in Set.Icc (-3 : ℝ) 3, ENNReal.ofReal (1 - (1 / 2 : ℝ) * g (w - u))) =
      ENNReal.ofReal (∫ w in (-3 : ℝ)..3, (1 - (1 / 2 : ℝ) * g (w - u))) := by
    intro u
    have hnn_w : ∀ w : ℝ, 0 ≤ 1 - (1 / 2 : ℝ) * g (w - u) := fun w => by linarith [hg_bdd (w - u)]
    have hfin : volume (Set.Icc (-3 : ℝ) 3) ≠ ∞ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne
    have hint_w : IntegrableOn (fun w : ℝ => 1 - (1 / 2 : ℝ) * g (w - u))
        (Set.Icc (-3 : ℝ) 3) volume := by
      refine (integrableOn_const hfin (C := (1 : ℝ))).mono'
        (measurable_const.sub (measurable_const.mul
          (hg_meas.comp (measurable_id.sub measurable_const)))).aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn_w w)]
      linarith [hg_nn (w - u)]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_w (ae_of_all _ hnn_w),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3)]
  simp_rw [hinner_w]
  have houter_int : IntegrableOn (fun u : ℝ => ∫ w in (-3 : ℝ)..3, (1 - (1 / 2 : ℝ) * g (w - u)))
      (Set.Icc (-3 : ℝ) 3) volume := by
    have hfin : volume (Set.Icc (-3 : ℝ) 3) ≠ ∞ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne
    have hrew_u : ∀ u : ℝ, (∫ w in (-3 : ℝ)..3, (1 - (1 / 2 : ℝ) * g (w - u))) =
        6 - (1 / 2 : ℝ) * ∫ w in (-3 : ℝ)..3, g (w - u) := by
      intro u
      have hint_gu : IntervalIntegrable (fun w => g (w - u)) volume (-3) 3 :=
        intervalIntegrable_of_bdd (hg_meas.comp (measurable_id.sub measurable_const))
          (fun w => hg_nn _) (fun w => hg_bdd _) (-3) 3
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable (-3) 3)
        (hint_gu.const_mul (1 / 2 : ℝ)), intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul]
      norm_num
    simp_rw [hrew_u]
    have hmeas_int : Measurable (fun u : ℝ => ∫ w in (-3 : ℝ)..3, g (w - u)) := by
      have hmeas_uw : Measurable (Function.uncurry fun u w : ℝ => ENNReal.ofReal (g (w - u))) :=
        ENNReal.measurable_ofReal.comp (hg_meas.comp (measurable_snd.sub measurable_fst))
      refine measurable_of_eq (ENNReal.measurable_toReal.comp
        (hmeas_uw.lintegral_prod_right' (ν := volume.restrict (Set.Ioc (-3 : ℝ) 3)))) fun u => ?_
      have hint_gu : IntegrableOn (fun w => g (w - u)) (Set.Ioc (-3 : ℝ) 3) volume :=
        (intervalIntegrable_of_bdd (hg_meas.comp (measurable_id.sub measurable_const))
          (fun w => hg_nn _) (fun w => hg_bdd _) (-3) 3).1
      dsimp only [Function.comp_apply, Function.uncurry]
      rw [intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3),
        ← ofReal_integral_eq_lintegral_ofReal hint_gu (ae_of_all _ fun w => hg_nn _),
        ENNReal.toReal_ofReal (integral_nonneg fun w => hg_nn _)]
    refine (integrableOn_const hfin (C := (6 : ℝ))).mono'
      (measurable_const.sub (measurable_const.mul hmeas_int)).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    have hle12 : ∫ w in (-3 : ℝ)..3, g (w - u) ≤ 12 := by
      have hint_gu : IntervalIntegrable (fun w => g (w - u)) volume (-3) 3 :=
        intervalIntegrable_of_bdd (hg_meas.comp (measurable_id.sub measurable_const))
          (fun w => hg_nn _) (fun w => hg_bdd _) (-3) 3
      have hle := intervalIntegral.integral_mono_on (by norm_num : (-3 : ℝ) ≤ 3) hint_gu
        (continuous_const.intervalIntegrable (-3) 3) (fun w _ => hg_bdd (w - u))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    have hnn_int : 0 ≤ ∫ w in (-3 : ℝ)..3, g (w - u) :=
      intervalIntegral.integral_nonneg (by norm_num) (fun w _ => hg_nn (w - u))
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have houter_nn : ∀ u : ℝ, 0 ≤ ∫ w in (-3 : ℝ)..3, (1 - (1 / 2 : ℝ) * g (w - u)) := fun u =>
    intervalIntegral.integral_nonneg (by norm_num) (fun w _ => by linarith [hg_bdd (w - u)])
  rw [← ofReal_integral_eq_lintegral_ofReal houter_int (ae_of_all _ houter_nn),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3),
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  have hrew_u : ∀ u : ℝ, (∫ w in (-3 : ℝ)..3, (1 - (1 / 2 : ℝ) * g (w - u))) =
      6 - (1 / 2 : ℝ) * ∫ w in (-3 : ℝ)..3, g (w - u) := by
    intro u
    have hint_gu : IntervalIntegrable (fun w => g (w - u)) volume (-3) 3 :=
      intervalIntegrable_of_bdd (hg_meas.comp (measurable_id.sub measurable_const))
        (fun w => hg_nn _) (fun w => hg_bdd _) (-3) 3
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable (-3) 3)
      (hint_gu.const_mul (1 / 2 : ℝ)), intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    norm_num
  simp_rw [hrew_u]
  have hint_inner_u : IntervalIntegrable (fun u : ℝ => ∫ w in (-3 : ℝ)..3, g (w - u))
      volume (-3) 3 := by
    have hmeas_uw : Measurable (Function.uncurry fun u w : ℝ => ENNReal.ofReal (g (w - u))) :=
      ENNReal.measurable_ofReal.comp (hg_meas.comp (measurable_snd.sub measurable_fst))
    have hmeas_u : Measurable (fun u : ℝ => ∫ w in (-3 : ℝ)..3, g (w - u)) := by
      refine measurable_of_eq (ENNReal.measurable_toReal.comp
        (hmeas_uw.lintegral_prod_right' (ν := volume.restrict (Set.Ioc (-3 : ℝ) 3)))) fun u => ?_
      have hint_gu : IntegrableOn (fun w => g (w - u)) (Set.Ioc (-3 : ℝ) 3) volume :=
        (intervalIntegrable_of_bdd (hg_meas.comp (measurable_id.sub measurable_const))
          (fun w => hg_nn _) (fun w => hg_bdd _) (-3) 3).1
      dsimp only [Function.comp_apply, Function.uncurry]
      rw [intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3),
        ← ofReal_integral_eq_lintegral_ofReal hint_gu (ae_of_all _ fun w => hg_nn _),
        ENNReal.toReal_ofReal (integral_nonneg fun w => hg_nn _)]
    refine intervalIntegrable_of_bdd (C := 12) hmeas_u (fun u =>
      intervalIntegral.integral_nonneg (by norm_num) (fun w _ => hg_nn _)) (fun u => ?_) (-3) 3
    have hint_gu : IntervalIntegrable (fun w => g (w - u)) volume (-3) 3 :=
      intervalIntegrable_of_bdd (hg_meas.comp (measurable_id.sub measurable_const))
        (fun w => hg_nn _) (fun w => hg_bdd _) (-3) 3
    have hle := intervalIntegral.integral_mono_on (by norm_num : (-3 : ℝ) ≤ 3) hint_gu
      (continuous_const.intervalIntegrable (-3) 3) (fun w _ => hg_bdd (w - u))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable (-3) 3)
    (hint_inner_u.const_mul (1 / 2 : ℝ)), intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, double_integral_abs_sub_eq hg_meas hg_nn hg_bdd hg_even]
  unfold loss
  dsimp [g]
  ring

private lemma mean_split [CompleteSpace E] {μ : Measure E} [SigmaFinite μ] [Measure.IsAddRightInvariant μ]
    {U : Set E} {p : E → ℝ} (hp : GoodDensity μ U p) (v : E) :
    ∫ y, split p v y • y ∂(μ.prod volume) = (∫ x, p x • x ∂μ, 3 - loss μ p v) := by
  have hq : GoodDensity (μ.prod volume) (liftSet U v) (split p v) := goodDensity_split hp v
  apply Prod.ext
  · rw [fst_integral hq.integrable_smul]
    exact mean_split_fst hp v
  · rw [snd_integral hq.integrable_smul]
    change ∫ y, split p v y * y.2 ∂(μ.prod volume) = 3 - loss μ p v
    exact mean_split_snd hp v

end

end SplitOperator

/- ### Part 5: Inductive signing theorem -/

private lemma sum_smul_inl {E : Type} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    (s : Finset ι) (ε : ι → ℝ) (v : ι → E) :
    ∑ i ∈ s, ε i • ((v i, (0 : ℝ)) : E × ℝ) = (∑ i ∈ s, ε i • v i, 0) := by
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  refine ⟨?_, ?_⟩ <;> simp

private theorem exists_signing_mem_open_convex :
    ∀ (n : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
      (μ : Measure E) [SigmaFinite μ] [Measure.IsAddRightInvariant μ]
      (U : Set E) (p : E → ℝ),
      GoodDensity μ U p →
      ∀ (v : Fin n → E), (∀ j, loss μ p (v j) ≤ 1) →
      ∃ ε : Fin n → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
        (∫ x, p x • x ∂μ) + ∑ j, ε j • v j ∈ U := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ _ _ _ μ _ _ U p hp _ _
    refine ⟨fun _ => 1, fun j => j.elim0, ?_⟩
    simpa using hp.mean_mem_U
  | succ n ih =>
    intro E _ _ _ _ _ _ μ _ _ U p hp v hv
    let v_last : E := v (Fin.last n)
    let v' : Fin n → E × ℝ := fun j => (v j.castSucc, 0)
    have hq : GoodDensity (μ.prod volume) (liftSet U v_last) (split p v_last) :=
      goodDensity_split hp v_last
    have hv' : ∀ j : Fin n, loss (μ.prod volume) (split p v_last) (v' j) ≤ 1 := fun j =>
      (loss_split_le hp v_last (v j.castSucc)).trans (hv j.castSucc)
    obtain ⟨ε', hε', hmem⟩ := ih (μ.prod volume) (liftSet U v_last) (split p v_last) hq v' hv'
    rw [mean_split hp v_last, sum_smul_inl, Prod.mk_add_mk, add_zero] at hmem
    have hβ : 2 ≤ 3 - loss μ p v_last := by linarith [hv (Fin.last n)]
    obtain ⟨e, he, hfinal⟩ := pullback_liftSet hp.convex_U hmem hβ
    refine ⟨Fin.snoc ε' e, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using he
      | cast j => simpa using hε' j
    · simpa [Fin.sum_univ_castSucc, add_assoc] using hfinal

/- ### Part 6: Product-cosine density on `(-C, C)^d` -/

private noncomputable def cosDensity1D (C : ℝ) (t : ℝ) : ℝ :=
  if |t| < C then Real.cos (Real.pi * t / (2 * C)) ^ 2 / C else 0

private noncomputable def cosDensity (C : ℝ) (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, cosDensity1D C (x k)

private def openCube (C : ℝ) (d : ℕ) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | ∀ k : Fin d, |x k| < C}

private lemma integral_cosDensity1D {C : ℝ} (hC : 0 < C) :
    ∫ t : ℝ, cosDensity1D C t = 1 := by
  have hind : cosDensity1D C =
      (Set.Ioo (-C) C).indicator (fun t => Real.cos (Real.pi * t / (2 * C)) ^ 2 / C) := by
    funext t
    unfold cosDensity1D
    by_cases ht : |t| < C
    · have hm : t ∈ Set.Ioo (-C) C := abs_lt.mp ht
      simp [ht, hm]
    · have hm : t ∉ Set.Ioo (-C) C := fun h => ht (abs_lt.mpr h)
      simp [ht, hm]
  rw [hind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -C ≤ C)]
  let F : ℝ → ℝ := fun t => (t / 2 + Real.sin (Real.pi * t / C) * (C / (2 * Real.pi))) / C
  have hderiv : ∀ t ∈ Set.uIcc (-C) C,
      HasDerivAt F (Real.cos (Real.pi * t / (2 * C)) ^ 2 / C) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => Real.pi * s / C) (Real.pi / C) t := by
      have h1 : HasDerivAt (fun s : ℝ => Real.pi * s) (Real.pi * 1) t :=
        (hasDerivAt_id t).const_mul Real.pi
      simpa [mul_one] using h1.div_const C
    have hsin : HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s / C))
        (Real.cos (Real.pi * t / C) * (Real.pi / C)) t :=
      hlin.sin
    have hterm2 : HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s / C) * (C / (2 * Real.pi)))
        (Real.cos (Real.pi * t / C) * (Real.pi / C) * (C / (2 * Real.pi))) t :=
      hsin.mul_const _
    have hterm1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t :=
      (hasDerivAt_id t).div_const 2
    have hF : HasDerivAt F
        ((1 / 2 + Real.cos (Real.pi * t / C) * (Real.pi / C) * (C / (2 * Real.pi))) / C) t :=
      (hterm1.add hterm2).div_const C
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hCne : C ≠ 0 := hC.ne'
    have htrig : Real.cos (Real.pi * t / C) = 2 * Real.cos (Real.pi * t / (2 * C)) ^ 2 - 1 := by
      have h2 : Real.pi * t / C = Real.pi * t / (2 * C) + Real.pi * t / (2 * C) := by
        rw [← add_div, ← two_mul, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [h2, Real.cos_add]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t / (2 * C))]
    have heq : (1 / 2 + Real.cos (Real.pi * t / C) * (Real.pi / C) * (C / (2 * Real.pi))) / C =
        Real.cos (Real.pi * t / (2 * C)) ^ 2 / C := by
      rw [htrig]
      field_simp; try ring
    rwa [heq] at hF
  have hcont : Continuous (fun t : ℝ => Real.cos (Real.pi * t / (2 * C)) ^ 2 / C) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-C) C)]
  dsimp [F]
  have hCne : C ≠ 0 := hC.ne'
  rw [mul_div_cancel_right₀ Real.pi hCne,
    show Real.pi * (-C) / C = -Real.pi by rw [mul_neg, neg_div, mul_div_cancel_right₀ Real.pi hCne],
    Real.sin_neg, Real.sin_pi]
  simp only [zero_mul, neg_zero, add_zero]
  rw [show C / 2 / C - -C / 2 / C = C / C by ring, div_self hCne]

private lemma goodDensity_cosDensity {C : ℝ} (hC : 0 < C) (d : ℕ) :
    GoodDensity (volume : Measure (Fin d → ℝ)) (openCube C d) (cosDensity C d) := by
  have hmeas1 : Measurable (cosDensity1D C) := by
    unfold cosDensity1D
    refine Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const) ?_ measurable_const
    exact (Real.continuous_cos.measurable.comp
      ((measurable_const.mul measurable_id).div_const _)).pow_const 2 |>.div_const C
  have hnn1 : ∀ t, 0 ≤ cosDensity1D C t := fun t => by
    unfold cosDensity1D
    split_ifs <;> positivity
  have hbdd1 : ∀ t, cosDensity1D C t ≤ 1 / C := fun t => by
    unfold cosDensity1D
    split_ifs
    · refine div_le_div_of_nonneg_right ?_ hC.le
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t / (2 * C))]
    · positivity
  have hint1 : Integrable (cosDensity1D C) volume := by
    have hind : cosDensity1D C =
        (Set.Ioo (-C) C).indicator (fun t => Real.cos (Real.pi * t / (2 * C)) ^ 2 / C) := by
      funext t
      unfold cosDensity1D
      by_cases ht : |t| < C
      · simp [ht, abs_lt.mp ht]
      · have hm : t ∉ Set.Ioo (-C) C := fun h => ht (abs_lt.mpr h)
        simp [ht, hm]
    rw [hind, integrable_indicator_iff measurableSet_Ioo]
    have hcont : Continuous (fun t : ℝ => Real.cos (Real.pi * t / (2 * C)) ^ 2 / C) := by fun_prop
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hmeas : Measurable (cosDensity C d) :=
    Finset.measurable_prod Finset.univ fun k _ => hmeas1.comp (measurable_pi_apply k)
  have hnn : ∀ x, 0 ≤ cosDensity C d x := fun x =>
    Finset.prod_nonneg fun k _ => hnn1 (x k)
  have hsupp : ∀ x, 0 < cosDensity C d x → x ∈ openCube C d := by
    intro x hpos k
    by_contra hge
    have h0 : cosDensity1D C (x k) = 0 := by simp [cosDensity1D, hge]
    have hp0 : cosDensity C d x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) h0
    linarith
  have hint : Integrable (cosDensity C d) volume :=
    Integrable.fintype_prod (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := fun _ => cosDensity1D C) (fun _ => hint1)
  have hint_eq : ∫ x : Fin d → ℝ, cosDensity C d x = 1 := by
    unfold cosDensity
    rw [integral_fintype_prod_volume_eq_pow (cosDensity1D C), integral_cosDensity1D hC, one_pow]
  refine
    { open_U := ?_
      convex_U := ?_
      measurable_p := hmeas
      nonneg_p := hnn
      bdd_p := ⟨(1 / C) ^ d, by positivity, fun x => by
        calc cosDensity C d x ≤ ∏ _k : Fin d, (1 / C) :=
              Finset.prod_le_prod (fun k _ => hnn1 (x k)) (fun k _ => hbdd1 (x k))
          _ = (1 / C) ^ d := by simp⟩
      supp_rad := ⟨C, hC.le, fun x hpos => by
        rw [pi_norm_le_iff_of_nonneg hC.le]
        intro k
        rw [Real.norm_eq_abs]
        exact (hsupp x hpos k).le⟩
      mass_one := ?_
      ae_supp_U := ae_of_all _ hsupp }
  · have heq : openCube C d = ⋂ k : Fin d, {x : Fin d → ℝ | |x k| < C} := by
      ext x; simp [openCube]
    rw [heq]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_Iio.preimage (continuous_abs.comp (continuous_apply k))
  · intro x hx y hy a b ha hb hab k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x k + b * y k| ≤ |a * x k| + |b * y k| := abs_add_le _ _
      _ = a * |x k| + b * |y k| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * C + b * C := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · nlinarith [hy k]
        · nlinarith [hx k, hy k]
      _ = C := by nlinarith
  · rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), hint_eq, ENNReal.ofReal_one]

private lemma mean_cosDensity_eq_zero {C : ℝ} (d : ℕ) :
    ∫ x : Fin d → ℝ, cosDensity C d x • x = 0 := by
  have heven : ∀ x : Fin d → ℝ, cosDensity C d (-x) = cosDensity C d x := by
    intro x
    unfold cosDensity cosDensity1D
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [Pi.neg_apply, abs_neg, mul_neg, neg_div, Real.cos_neg]
  set m : Fin d → ℝ := ∫ x : Fin d → ℝ, cosDensity C d x • x
  have hneg : m = -m := by
    calc m = ∫ x : Fin d → ℝ, cosDensity C d (-x) • (-x) :=
          (integral_neg_eq_self (fun x : Fin d → ℝ => cosDensity C d x • x) volume).symm
      _ = ∫ x : Fin d → ℝ, -(cosDensity C d x • x) := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          rw [heven x, smul_neg]
      _ = -m := integral_neg _
  ext k
  have hk := congrFun hneg k
  simp only [Pi.neg_apply, Pi.zero_apply] at hk ⊢
  linarith

end AkbasSraH1

theorem OMA.solution : OMA.R_aist_optimal_komlos_constant_R1.H1 := by
  intro C hC d n v hv
  have hgood := AkbasSraH1.goodDensity_cosDensity hC d
  obtain ⟨ε, hε, hmem⟩ := AkbasSraH1.exists_signing_mem_open_convex n
    (MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ))
    (AkbasSraH1.openCube C d) (AkbasSraH1.cosDensity C d) hgood v hv
  rw [AkbasSraH1.mean_cosDensity_eq_zero d, zero_add] at hmem
  refine ⟨ε, hε, fun i => ?_⟩
  have hi := hmem i
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
