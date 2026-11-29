import OMAStatements.S_arxiv_2407_06734

-- Credit: @Ico-NLE
-- Truncating the input to a compact interval adds two jumps. Passing to the
-- limit in the compact-support estimate recovers their net contribution.

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.R_arxiv_2407_06734_R1

open OMA.S_arxiv_2407_06734 (cmax)

/-- The ordinary sharp variation inequality for nonnegative compactly supported step functions. -/
def H1 : Prop :=
  ∀ g : ℝ → ℝ, (∀ x, 0 ≤ g x) → BoundedVariationOn g univ →
    (∃ R : ℝ, ∀ x ∉ Icc (-R) R, g x = 0) →
    (∃ cuts : Finset ℝ, ∀ x y : ℝ, x ≤ y →
      Disjoint (Icc x y) (cuts : Set ℝ) → g x = g y) →
    eVariationOn (cmax g) univ ≤ eVariationOn g univ

/-- Uniform step approximation of compactly supported BV data with no increase in variation. -/
def H2 : Prop :=
  ∀ f : ℝ → ℝ, (∀ x, 0 ≤ f x) → BoundedVariationOn f univ →
    (∃ R : ℝ, ∀ x ∉ Icc (-R) R, f x = 0) →
    ∀ ε : ℝ, 0 < ε → ∃ g : ℝ → ℝ,
      (∀ x, 0 ≤ g x) ∧ (∃ R : ℝ, ∀ x ∉ Icc (-R) R, g x = 0) ∧
      (∃ cuts : Finset ℝ, ∀ x y : ℝ, x ≤ y →
        Disjoint (Icc x y) (cuts : Set ℝ) → g x = g y) ∧
      eVariationOn g univ ≤ eVariationOn f univ ∧ ∀ x, |g x - f x| ≤ ε

section

private lemma bv_measurable {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) :
    Measurable f := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hf.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  exact (monotoneOn_univ.mp hp).measurable.sub (monotoneOn_univ.mp hq).measurable

private lemma bv_bound {f : ℝ → ℝ} (hf : BoundedVariationOn f univ)
    (hn : ∀ x, 0 ≤ f x) :
    ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  refine ⟨(eVariationOn f univ).toReal + f 0, fun x => ?_⟩
  rw [abs_of_nonneg (hn x)]
  linarith [hf.sub_le (x := x) (y := 0) (mem_univ _) (mem_univ _)]

private lemma interval_integrable_bound {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (by simp [Real.volume_uIoc]) hf.aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hC x))

private lemma average_bound {f : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (x : ℝ) (r : {r : ℝ // 0 < r}) :
    (1 / (2 * (r : ℝ))) * (∫ y in (x - r)..(x + r), |f y|) ≤ C := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x - (r : ℝ)) (b := x + (r : ℝ)) (f := fun y => |f y|)
    (C := C) (fun y _ => by simpa [Real.norm_eq_abs] using hC y)
  have hr : 0 < (r : ℝ) := r.2
  rw [show x + (r : ℝ) - (x - (r : ℝ)) = 2 * r by ring,
    abs_of_pos (by positivity : 0 < 2 * (r : ℝ))] at h
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  simpa [Real.norm_eq_abs, mul_comm] using (le_abs_self _).trans h

private lemma average_le_cmax {f : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (x : ℝ) (r : {r : ℝ // 0 < r}) :
    (1 / (2 * (r : ℝ))) * (∫ y in (x - r)..(x + r), |f y|) ≤ cmax f x := by
  let A (s : {r : ℝ // 0 < r}) : ℝ :=
    (1 / (2 * (s : ℝ))) * ∫ y in (x - s)..(x + s), |f y|
  change A r ≤ iSup A
  exact le_ciSup ⟨C, fun _ ⟨s, hs⟩ => hs ▸ average_bound hC x s⟩ r

private lemma cmax_nonneg {f : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) (x : ℝ) :
    0 ≤ cmax f x := by
  exact (mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith : x - 1 ≤ x + 1)
      (fun _ _ => abs_nonneg _))).trans (average_le_cmax hC x ⟨1, zero_lt_one⟩)

private lemma cmax_le_add {f g : ℝ → ℝ} (fn : ∀ x, 0 ≤ f x) (gn : ∀ x, 0 ≤ g x)
    (fm : Measurable f) (gm : Measurable g) {C D ε : ℝ}
    (fC : ∀ x, |f x| ≤ C) (gD : ∀ x, |g x| ≤ D)
    (h : ∀ x, f x ≤ g x + ε) (x : ℝ) :
    cmax f x ≤ cmax g x + ε := by
  unfold cmax
  apply ciSup_le
  intro r
  have hr : 0 < (r : ℝ) := r.2
  have hden : 0 < 2 * (r : ℝ) := by positivity
  have hmono := intervalIntegral.integral_mono (by linarith : x - (r : ℝ) ≤ x + r)
    (interval_integrable_bound fm fC _ _)
    ((interval_integrable_bound gm gD _ _).add intervalIntegrable_const) h
  rw [intervalIntegral.integral_add (interval_integrable_bound gm gD _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
    show x + (r : ℝ) - (x - r) = 2 * r by ring] at hmono
  rw [show (fun y => |f y|) = f by ext y; exact abs_of_nonneg (fn y)]
  have hg := average_le_cmax gD x r
  rw [show (fun y => |g y|) = g by ext y; exact abs_of_nonneg (gn y)] at hg
  change _ ≤ cmax g x + ε
  rw [one_div_mul_eq_div, div_le_iff₀ hden]
  rw [one_div_mul_eq_div, div_le_iff₀ hden] at hg
  calc
    _ ≤ (∫ y in (x - r)..(x + r), g y) + 2 * (r : ℝ) * ε := hmono
    _ ≤ (cmax g x + ε) * (2 * (r : ℝ)) := by linarith

private lemma variation_add_le_of_pointwise {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {s : Set ℝ} {A B : ι → ℝ≥0∞} {a b : ℝ≥0∞}
    (hs : s.Nonempty) (hF : ∀ x ∈ s, Tendsto (fun i => F i x) l (𝓝 (f x)))
    (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b))
    (h : ∀ᶠ i in l, eVariationOn (F i) s + A i ≤ B i) :
    eVariationOn f s + a ≤ b := by
  obtain ⟨x, hx⟩ := hs
  let : Nonempty (ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s }) :=
    ⟨⟨0, ⟨fun _ => x, monotone_const, fun _ => hx⟩⟩⟩
  rw [eVariationOn, ENNReal.iSup_add]
  apply iSup_le
  rintro ⟨n, u, hu, hus⟩
  change (∑ j ∈ Finset.range n, edist (f (u (j + 1))) (f (u j))) + a ≤ b
  refine le_of_tendsto_of_tendsto
    (f := fun i => (∑ j ∈ Finset.range n, edist (F i (u (j + 1))) (F i (u j))) + A i)
    ?_ hB ?_
  · exact (tendsto_finsetSum _ (fun i _ =>
      (hF (u (i + 1)) (hus _)).edist (hF (u i) (hus _)))).add hA
  · exact h.mono (fun i hi => (add_le_add (eVariationOn.sum_le (f := F i) (n := n) hu hus) le_rfl).trans hi)

private lemma compact_contraction (step : H1) (approx : H2)
    {f : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x) (hv : BoundedVariationOn f univ)
    (hs : ∃ R : ℝ, ∀ x ∉ Icc (-R) R, f x = 0) :
    eVariationOn (cmax f) univ ≤ eVariationOn f univ := by
  let ε (n : ℕ) : ℝ := (1 : ℝ) / (n + 1)
  have he (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose g hg₀ hg₁ hg₂ hg₃ hg₄ using fun n => approx f hn hv hs (ε n) (he n)
  have hgv (n : ℕ) : BoundedVariationOn (g n) univ := ne_top_of_le_ne_top hv (hg₃ n)
  obtain ⟨C, hC⟩ := bv_bound hv hn
  have ht : ∀ x ∈ (univ : Set ℝ), Tendsto (fun n => cmax (g n) x) atTop (𝓝 (cmax f x)) := by
    intro x _
    rw [← tendsto_sub_nhds_zero_iff]
    apply squeeze_zero_norm' (a := ε)
    · exact Filter.Eventually.of_forall fun n => by
        obtain ⟨D, hD⟩ := bv_bound (hgv n) (hg₀ n)
        have hfg := cmax_le_add hn (hg₀ n) (bv_measurable hv) (bv_measurable (hgv n))
          hC hD (fun y => by linarith [(abs_le.mp (hg₄ n y)).1]) x
        have hgf := cmax_le_add (hg₀ n) hn (bv_measurable (hgv n)) (bv_measurable hv)
          hD hC (fun y => by linarith [(abs_le.mp (hg₄ n y)).2]) x
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using variation_add_le_of_pointwise univ_nonempty ht (A := fun _ => 0) (B := fun _ => _)
    tendsto_const_nhds tendsto_const_nhds
    (Eventually.of_forall fun n => by
      simpa using (step (g n) (hg₀ n) (hgv n) (hg₁ n) (hg₂ n)).trans (hg₃ n))

private lemma monotone_variation_le {g : ℝ → ℝ} {s : Set ℝ} {C : ℝ}
    (hm : MonotoneOn g s) (hb : ∀ x ∈ s, ∀ y ∈ s, g y - g x ≤ C) :
    eVariationOn g s ≤ ENNReal.ofReal C := by
  rw [eVariationOn.eq_biSup_inter_Icc]
  simp only [iSup_le_iff, Prod.forall, mem_ofPred_eq]
  intro x y ⟨hx, hy, _⟩
  rw [hm.eVariationOn_eq hx hy]
  exact ENNReal.ofReal_le_ofReal (hb x hx y hy)

private lemma neg_variation (g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => -g x) s = eVariationOn g s := by
  simp [eVariationOn, edist_dist, Real.dist_eq]

private lemma cutoff_variation {f : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x) {l u : ℝ} (hlu : l ≤ u) :
    eVariationOn ((Icc l u).indicator f) univ ≤
      eVariationOn f univ + ENNReal.ofReal (f l + f u) := by
  classical
  let g := (Icc l u).indicator f
  have h_left (x : ℝ) (hx : x < l) : g x = 0 := by
    exact indicator_of_notMem (fun h => hx.not_ge h.1) _
  have h_right (x : ℝ) (hx : u < x) : g x = 0 := by
    exact indicator_of_notMem (fun h => hx.not_ge h.2) _
  have hl : g l = f l := indicator_of_mem (show l ∈ Icc l u from ⟨le_rfl, hlu⟩) _
  have hu : g u = f u := indicator_of_mem (show u ∈ Icc l u from ⟨hlu, le_rfl⟩) _
  have hleft : eVariationOn g (Iic l) ≤ ENNReal.ofReal (f l) := by
    apply monotone_variation_le
    · intro x hx y hy hxy
      change x ≤ l at hx
      change y ≤ l at hy
      rcases hx.lt_or_eq with hx | hx
      · rw [h_left x hx]
        rcases hy.lt_or_eq with hy | hy
        · simp [h_left y hy]
        · simpa [hy, hl] using hn l
      · rw [le_antisymm hxy (hy.trans_eq hx.symm)]
    · intro x hx y hy
      change x ≤ l at hx
      change y ≤ l at hy
      rcases hx.lt_or_eq with hx | rfl <;> rcases hy.lt_or_eq with hy | rfl
      all_goals simp_all
  have hright : eVariationOn g (Ici u) ≤ ENNReal.ofReal (f u) := by
    rw [← neg_variation]
    apply monotone_variation_le
    · intro x hx y hy hxy
      change u ≤ x at hx
      change u ≤ y at hy
      change -g x ≤ -g y
      rcases hx.eq_or_lt with hx | hx
      · rcases hy.eq_or_lt with hy | hy
        · rw [← hx, ← hy]
        · rw [← hx, hu, h_right y hy]
          linarith [hn u]
      · rw [h_right x hx, h_right y (hx.trans_le hxy)]
    · intro x hx y hy
      change u ≤ x at hx
      change u ≤ y at hy
      rcases hx.eq_or_lt with rfl | hx <;> rcases hy.eq_or_lt with rfl | hy
      all_goals simp_all
  change eVariationOn g univ ≤ _
  nth_rw 1 [← Iic_union_Ici (a := u)]
  rw [eVariationOn.union g isGreatest_Iic isLeast_Ici,
    ← Iic_union_Icc_eq_Iic hlu, eVariationOn.union g isGreatest_Iic (isLeast_Icc hlu),
    eVariationOn.congr (f := g) (g := f) (fun _ hx => indicator_of_mem hx _),
    ENNReal.ofReal_add (hn l) (hn u)]
  calc
    _ ≤ ENNReal.ofReal (f l) + eVariationOn f univ + ENNReal.ofReal (f u) :=
      add_le_add (add_le_add hleft (eVariationOn.mono _ (subset_univ _))) hright
    _ = _ := by ac_rfl

private lemma cutoff_cmax_tendsto {f : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ f x) (fm : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (x : ℝ) :
    Tendsto (fun R : ℝ => cmax ((Icc (-R) R).indicator f) x) atTop (𝓝 (cmax f x)) := by
  classical
  let g (R : ℝ) := (Icc (-R) R).indicator f
  have hn' (R : ℝ) (y : ℝ) : 0 ≤ g R y := by
    by_cases h : y ∈ Icc (-R) R <;> simp [g, h, hn y]
  have hc0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hb (R : ℝ) (y : ℝ) : |g R y| ≤ C := by
    by_cases h : y ∈ Icc (-R) R <;> simp [g, h, hC y, hc0]
  apply tendsto_order.2
  constructor
  · intro d hd
    have hx : ∃ r : {r : ℝ // 0 < r},
        d < (1 / (2 * (r : ℝ))) * (∫ y in (x - r)..(x + r), |f y|) := by
      by_contra! h
      exact hd.not_ge (ciSup_le h)
    obtain ⟨r, hr⟩ := hx
    have hr₀ : 0 < (r : ℝ) := r.2
    filter_upwards [eventually_ge_atTop (|x| + (r : ℝ))] with R hR
    have heq : (∫ y in (x - r)..(x + r), |g R y|) = ∫ y in (x - r)..(x + r), |f y| := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by linarith : x - (r : ℝ) ≤ x + r)]
      exact fun y hy => congrArg abs (indicator_of_mem
        (show y ∈ Icc (-R) R from
          ⟨by linarith [hy.1, neg_abs_le x], by linarith [hy.2, le_abs_self x]⟩) _)
    exact hr.trans_le (heq ▸ average_le_cmax (hb R) x r)
  · intro d hd
    refine Eventually.of_forall fun R => ?_
    have h := cmax_le_add (hn' R) hn (fm.indicator measurableSet_Icc) fm (hb R) hC
      (ε := 0) (fun y => by
        by_cases hy : y ∈ Icc (-R) R <;> simp [g, hy, hn y]) x
    exact (by simpa using h : cmax (g R) x ≤ cmax f x).trans_lt hd

private lemma cmax_small_far {g : ℝ → ℝ} (hn : ∀ x, 0 ≤ g x)
    (gm : Measurable g) {C R : ℝ} (hC : ∀ x, |g x| ≤ C)
    (hs : ∀ x ∉ Icc (-R) R, g x = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, ∀ x : ℝ, T ≤ |x| → cmax g x < ε := by
  classical
  have hgi : Integrable g := by
    have h : IntegrableOn g (Icc (-R) R) volume :=
      Measure.integrableOn_of_bounded (by simp) gm.aestronglyMeasurable
        (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)
    rw [← integrable_indicator_iff measurableSet_Icc] at h
    have eq : (Icc (-R) R).indicator g = g := by
      ext y
      by_cases hy : y ∈ Icc (-R) R <;> simp [hy, hs]
    rwa [eq] at h
  let I := ∫ y, g y
  have hI : 0 ≤ I := integral_nonneg hn
  refine ⟨R + I / ε + 1, fun x hx => ?_⟩
  have hgap : 0 < |x| - R := by linarith [div_nonneg hI he.le]
  have hf : cmax g x ≤ I / (2 * (|x| - R)) := by
    unfold cmax
    apply ciSup_le
    intro r
    have hr : 0 < (r : ℝ) := r.2
    have hden : 0 < 2 * (r : ℝ) := by positivity
    rw [one_div_mul_eq_div]
    by_cases hreach : |x| - R ≤ (r : ℝ)
    · have hib : (∫ y in (x - r)..(x + r), |g y|) ≤ I := by
        simp_rw [abs_of_nonneg (hn _)]
        rw [intervalIntegral.integral_of_le (by linarith : x - (r : ℝ) ≤ x + r)]
        exact setIntegral_le_integral hgi (Eventually.of_forall hn)
      exact (div_le_div_of_nonneg_right hib hden.le).trans
        (div_le_div_of_nonneg_left hI (by positivity) (by linarith))
    · have hz : (∫ y in (x - r)..(x + r), |g y|) = 0 := by
        trans ∫ _ in (x - r)..(x + r), (0 : ℝ)
        · apply intervalIntegral.integral_congr
          rw [uIcc_of_le (by linarith : x - (r : ℝ) ≤ x + r)]
          intro y hy
          have hy' : y ∉ Icc (-R) R := by
            intro h
            have habsy : |y| ≤ R := abs_le.mpr h
            have hd : |x - y| ≤ (r : ℝ) := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
            have hh := abs_add_le (x - y) y
            rw [sub_add_cancel] at hh
            linarith
          simp [hs y hy']
        · simp
      rw [hz, zero_div]
      positivity
  apply hf.trans_lt
  rw [div_lt_iff₀ (by positivity)]
  have hh := (div_le_iff₀ he).mp (show I / ε ≤ |x| - R - 1 by linarith)
  nlinarith

private lemma variation_with_ends (g : ℝ → ℝ) {p q x y : ℝ}
    (hxp : x ≤ p) (hpq : p ≤ q) (hqy : q ≤ y) :
    eVariationOn g (Icc p q) + edist (g p) (g x) + edist (g q) (g y) ≤
      eVariationOn g univ := by
  have h₁ := eVariationOn.edist_le g
    (show p ∈ Icc x p from ⟨hxp, le_rfl⟩) (show x ∈ Icc x p from ⟨le_rfl, hxp⟩)
  have h₂ := eVariationOn.edist_le g
    (show q ∈ Icc q y from ⟨le_rfl, hqy⟩) (show y ∈ Icc q y from ⟨hqy, le_rfl⟩)
  calc
    _ ≤ (eVariationOn g (Icc x p) + eVariationOn g (Icc p q)) + eVariationOn g (Icc q y) := by
      rw [add_comm (eVariationOn g (Icc p q))]
      exact add_le_add (add_le_add h₁ le_rfl) h₂
    _ = eVariationOn g (Icc x y) := by
      rw [← eVariationOn.union g (isGreatest_Icc hxp) (isLeast_Icc hpq),
        Icc_union_Icc_eq_Icc hxp hpq,
        ← eVariationOn.union g (isGreatest_Icc (hxp.trans hpq)) (isLeast_Icc hqy),
        Icc_union_Icc_eq_Icc (hxp.trans hpq) hqy]
    _ ≤ _ := eVariationOn.mono _ (subset_univ _)

private lemma compact_variation_with_ends {g : ℝ → ℝ} (hn : ∀ x, 0 ≤ g x)
    (gm : Measurable g) {C R : ℝ} (hC : ∀ x, |g x| ≤ C)
    (hs : ∀ x ∉ Icc (-R) R, g x = 0) {p q : ℝ} (hpq : p ≤ q) :
    eVariationOn (cmax g) (Icc p q) + ENNReal.ofReal (cmax g p + cmax g q) ≤
      eVariationOn (cmax g) univ := by
  have ht (σ : ℝ) (hσ : |σ| = 1) :
      Tendsto (fun t : ℝ => cmax g (σ * t)) atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · exact fun b hb => Eventually.of_forall fun _ => hb.trans_le (cmax_nonneg hC _)
    · intro ε he
      obtain ⟨T, hT⟩ := cmax_small_far hn gm hC hs he
      filter_upwards [eventually_ge_atTop T] with t ht
      exact hT _ (by simpa [abs_mul, hσ] using ht.trans (le_abs_self t))
  have hp := (tendsto_const_nhds (x := cmax g p)).edist (ht (-1) (by norm_num))
  have hq := (tendsto_const_nhds (x := cmax g q)).edist (ht 1 (by norm_num))
  have hlim : Tendsto
      (fun t : ℝ => eVariationOn (cmax g) (Icc p q) +
        edist (cmax g p) (cmax g (-t)) + edist (cmax g q) (cmax g t))
      atTop (𝓝 (eVariationOn (cmax g) (Icc p q) +
        edist (cmax g p) 0 + edist (cmax g q) 0)) := by
    simpa only [neg_one_mul, one_mul] using (tendsto_const_nhds.add hp).add hq
  rw [ENNReal.ofReal_add (cmax_nonneg hC p) (cmax_nonneg hC q), ← add_assoc]
  have hh := le_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop (-p), eventually_ge_atTop q] with t hp' hq'
    exact variation_with_ends (cmax g) (by linarith) hpq hq')
  simpa [edist_dist, Real.dist_eq, abs_of_nonneg (cmax_nonneg hC p),
    abs_of_nonneg (cmax_nonneg hC q)] using hh

private lemma midpoint_le_cmax {f : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x)
    (fm : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    {a b : ℝ} (ha : Tendsto f atTop (𝓝 a)) (hb : Tendsto f atBot (𝓝 b)) (x : ℝ) :
    (a + b) / 2 ≤ cmax f x := by
  apply le_of_forall_lt
  intro d hd
  let ε := ((a + b) / 2 - d) / 2
  have he : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨u, hu⟩ := eventually_atTop.1 (ha.eventually_const_lt (show a - ε < a by linarith))
  obtain ⟨t, ht⟩ := eventually_atBot.1 (hb.eventually_const_lt (show b - ε < b by linarith))
  let v := min t u
  let error := (v - x) * (b - ε) + (x - u) * (a - ε)
  have hv₁ : v ≤ t := min_le_left _ _
  have hv₂ : v ≤ u := min_le_right _ _
  have hden : 0 < 2 * ((a + b) / 2 - ε - d) := by dsimp [ε]; linarith
  let R := max (|v - x| + |u - x|) (|error| / (2 * ((a + b) / 2 - ε - d))) + 1
  have hR : 0 < R := by
    dsimp [R]
    linarith [le_max_left (|v - x| + |u - x|) (|error| / (2 * ((a + b) / 2 - ε - d))),
      abs_nonneg (v - x), abs_nonneg (u - x)]
  have hRv : x - R ≤ v := by
    dsimp [R]
    linarith [le_max_left (|v - x| + |u - x|) (|error| / (2 * ((a + b) / 2 - ε - d))),
      neg_abs_le (v - x), abs_nonneg (u - x)]
  have huR : u ≤ x + R := by
    dsimp [R]
    linarith [le_max_left (|v - x| + |u - x|) (|error| / (2 * ((a + b) / 2 - ε - d))),
      le_abs_self (u - x), abs_nonneg (v - x)]
  have hbi := interval_integrable_bound fm hC (x - R) v
  have hmi := interval_integrable_bound fm hC v u
  have hai := interval_integrable_bound fm hC u (x + R)
  have hleft : (v - (x - R)) * (b - ε) ≤ ∫ y in (x - R)..v, f y := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hRv intervalIntegrable_const hbi
        (fun y hy => (ht y (hy.2.trans hv₁)).le)
  have hright : (x + R - u) * (a - ε) ≤ ∫ y in u..(x + R), f y := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on huR intervalIntegrable_const hai
        (fun y hy => (hu y hy.1).le)
  have hmid := intervalIntegral.integral_nonneg (μ := volume) hv₂ (fun y _ => hn y)
  have hs := intervalIntegral.integral_add_adjacent_intervals hbi (hmi.trans hai)
  rw [← intervalIntegral.integral_add_adjacent_intervals hmi hai] at hs
  have hh := average_le_cmax hC x ⟨R, hR⟩
  change (1 / (2 * R)) * (∫ y in (x - R)..(x + R), |f y|) ≤ cmax f x at hh
  simp_rw [abs_of_nonneg (hn _)] at hh
  refine lt_of_lt_of_le ?_ hh
  rw [one_div_mul_eq_div, lt_div_iff₀ (by linarith)]
  have herr : |error| < R * (2 * ((a + b) / 2 - ε - d)) := by
    rw [← div_lt_iff₀ hden]
    dsimp [R]
    linarith [le_max_right (|v - x| + |u - x|) (|error| / (2 * ((a + b) / 2 - ε - d)))]
  exact lt_of_lt_of_le (by dsimp [error] at herr; nlinarith [neg_abs_le error])
    (show (v - (x - R)) * (b - ε) + (x + R - u) * (a - ε) ≤
        ∫ y in (x - R)..(x + R), f y by linarith)

private lemma tail_average_lower {f : ℝ → ℝ} (hn : ∀ x, 0 ≤ f x)
    (fm : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {x d : ℝ}
    (hl : ∀ y ∈ Icc (x - 1) (x + 1), d ≤ f y) : d ≤ cmax f x := by
  have h := intervalIntegral.integral_mono_on (by linarith : x - 1 ≤ x + 1)
    (f := fun _ => d) intervalIntegrable_const (interval_integrable_bound fm hC _ _) hl
  rw [intervalIntegral.integral_const, smul_eq_mul, show x + 1 - (x - 1) = 2 by ring] at h
  have hh := average_le_cmax hC x ⟨1, zero_lt_one⟩
  change 1 / (2 * (1 : ℝ)) * (∫ y in (x - 1)..(x + 1), |f y|) ≤ cmax f x at hh
  simp_rw [abs_of_nonneg (hn _)] at hh
  linarith

private lemma interval_bound (step : H1) (approx : H2) {f : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ f x) (hv : BoundedVariationOn f univ)
    {a b : ℝ} (ha : Tendsto f atTop (𝓝 a)) (hb : Tendsto f atBot (𝓝 b))
    {p q : ℝ} (hpq : p ≤ q) :
    eVariationOn (cmax f) (Icc p q) + ENNReal.ofReal (cmax f p + cmax f q) ≤
      eVariationOn f univ + ENNReal.ofReal (b + a) := by
  classical
  let g (R : ℝ) := (Icc (-R) R).indicator f
  obtain ⟨C, hC⟩ := bv_bound hv hn
  have fm := bv_measurable hv
  have ht (x : ℝ) : Tendsto (fun R : ℝ => cmax (g R) x) atTop (𝓝 (cmax f x)) :=
    cutoff_cmax_tendsto hn fm hC x
  have hA : Tendsto (fun R : ℝ => ENNReal.ofReal (cmax (g R) p + cmax (g R) q)) atTop
      (𝓝 (ENNReal.ofReal (cmax f p + cmax f q))) := ENNReal.tendsto_ofReal ((ht p).add (ht q))
  have hB : Tendsto (fun R : ℝ => eVariationOn f univ + ENNReal.ofReal (f (-R) + f R)) atTop
      (𝓝 (eVariationOn f univ + ENNReal.ofReal (b + a))) :=
    tendsto_const_nhds.add (ENNReal.tendsto_ofReal ((hb.comp tendsto_neg_atTop_atBot).add ha))
  apply variation_add_le_of_pointwise (nonempty_Icc.mpr hpq) (fun x _ => ht x) hA hB
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have g₀ (y : ℝ) : 0 ≤ g R y := by
    by_cases h : y ∈ Icc (-R) R <;> simp [g, h, hn]
  have g₁ (y : ℝ) (hy : y ∉ Icc (-R) R) : g R y = 0 := indicator_of_notMem hy _
  have hcut := cutoff_variation hn (show -R ≤ R by linarith)
  have gv : BoundedVariationOn (g R) univ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hv, ENNReal.ofReal_ne_top⟩) hcut
  obtain ⟨D, hD⟩ := bv_bound gv g₀
  exact (compact_variation_with_ends g₀ (bv_measurable gv) hD g₁ hpq).trans
    ((compact_contraction step approx g₀ gv ⟨R, g₁⟩).trans hcut)

private lemma nonnegative_contraction (step : H1) (approx : H2) {f : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ f x) (hv : BoundedVariationOn f univ)
    {a b : ℝ} (ha : Tendsto f atTop (𝓝 a)) (hb : Tendsto f atBot (𝓝 b)) :
    eVariationOn (cmax f) univ + ENNReal.ofReal (|a - b| / 2) ≤ eVariationOn f univ := by
  have ha₀ : 0 ≤ a := ge_of_tendsto ha (Eventually.of_forall hn)
  have hb₀ : 0 ≤ b := ge_of_tendsto hb (Eventually.of_forall hn)
  obtain ⟨C, hC⟩ := bv_bound hv hn
  have fm := bv_measurable hv
  have hm (x : ℝ) := midpoint_le_cmax hn fm hC ha hb x
  have hI (p₀ q₀ : ℝ) (hpq : p₀ ≤ q₀) :
      eVariationOn (cmax f) (Icc p₀ q₀) + ENNReal.ofReal (max a b + (a + b) / 2) ≤
        eVariationOn f univ + ENNReal.ofReal (b + a) := by
    have h (ε : ℝ) (he : 0 < ε) :
        eVariationOn (cmax f) (Icc p₀ q₀) +
          ENNReal.ofReal (max a b + (a + b) / 2 - ε) ≤
        eVariationOn f univ + ENNReal.ofReal (b + a) := by
      obtain ⟨u, hu⟩ := eventually_atTop.1 (ha.eventually_const_lt (show a - ε < a by linarith))
      obtain ⟨t, ht⟩ := eventually_atBot.1 (hb.eventually_const_lt (show b - ε < b by linarith))
      let p := min p₀ (t - 1)
      let q := max q₀ (u + 1)
      have hp : p ≤ p₀ := min_le_left _ _
      have hq : q₀ ≤ q := le_max_left _ _
      have hp' : p + 1 ≤ t := by linarith [min_le_right p₀ (t - 1)]
      have hq' : u ≤ q - 1 := by linarith [le_max_right q₀ (u + 1)]
      have hpM : b - ε ≤ cmax f p :=
        tail_average_lower hn fm hC (fun y hy => (ht y (hy.2.trans hp')).le)
      have hqM : a - ε ≤ cmax f q :=
        tail_average_lower hn fm hC (fun y hy => (hu y (hq'.trans hy.1)).le)
      have hsum : max a b + (a + b) / 2 - ε ≤ cmax f p + cmax f q := by
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]
          linarith [hm q]
        · rw [max_eq_left hba]
          linarith [hm p]
      exact (add_le_add (eVariationOn.mono _ (Icc_subset_Icc hp hq))
        (ENNReal.ofReal_le_ofReal hsum)).trans (interval_bound step approx hn hv ha hb
          (hp.trans (hpq.trans hq)))
    have ht : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim := (tendsto_const_nhds (x := eVariationOn (cmax f) (Icc p₀ q₀))).add
      (ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := max a b + (a + b) / 2)).sub ht))
    have hh := le_of_tendsto hlim (Eventually.of_forall fun n => h _ (by positivity))
    simpa using hh
  have hfull : eVariationOn (cmax f) univ + ENNReal.ofReal (max a b + (a + b) / 2) ≤
      eVariationOn f univ + ENNReal.ofReal (b + a) := by
    nth_rw 1 [eVariationOn]
    let : Nonempty (ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ (univ : Set ℝ) }) :=
      ⟨⟨0, ⟨fun _ => 0, monotone_const, fun _ => mem_univ _⟩⟩⟩
    rw [ENNReal.iSup_add]
    apply iSup_le
    rintro ⟨n, u, hu, _⟩
    refine (add_le_add ?_ le_rfl).trans (hI (u 0) (u n) (hu (Nat.zero_le n)))
    exact eVariationOn.sum_le_of_monotoneOn_Iic (hu.monotoneOn _)
      (fun i hi => ⟨hu (Nat.zero_le i), hu hi⟩)
  have hmax : max a b + (a + b) / 2 = |a - b| / 2 + (b + a) := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)]
      ring
    · rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba)]
      ring
  rw [hmax, ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc] at hfull
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hfull

end

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2407_06734.main := by
  intro step approx f hv a b ha hb
  let g (x : ℝ) := |f x|
  have habs : LipschitzWith 1 (abs : ℝ → ℝ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq] using abs_abs_sub_abs_le x y
  have hgv : eVariationOn g univ ≤ eVariationOn f univ := by
    simpa [g, Function.comp_def] using
      habs.lipschitzOnWith.comp_eVariationOn_le (g := f) (mapsTo_univ f univ)
  have hmax : cmax g = cmax f := by
    ext x
    simp [cmax, g]
  have h := nonnegative_contraction step approx (f := g) (fun x => abs_nonneg (f x))
    (ne_top_of_le_ne_top hv hgv) ha.abs hb.abs
  rw [hmax] at h
  exact h.trans hgv

end OMA.R_arxiv_2407_06734_R1
