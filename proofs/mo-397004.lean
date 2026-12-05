import OMAStatements.S_mo_397004

open Set Filter MeasureTheory Asymptotics Metric
open scoped ContDiff Topology ENNReal NNReal BigOperators

namespace OMA.S_mo_397004

lemma limit_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℕ → E → ℝ} {f : E → ℝ}
    (hc : ∀ i, ConvexOn ℝ univ (F i)) (h : ∀ x, Tendsto (fun i => F i x) atTop (𝓝 (f x))) :
    ConvexOn ℝ univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy p q hp hq hpq
  exact le_of_tendsto_of_tendsto (h _) (((h x).const_smul p).add ((h y).const_smul q))
    (Eventually.of_forall fun i => (hc i).2 hx hy hp hq hpq)

lemma tangent_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {f : E → ℝ} {t d : ℝ} {v : E} {s : Set E} {K : ℝ≥0}
    (hγ : HasDerivAt γ v t) (hf : HasDerivAt (f ∘ γ) d t)
    (hs : s ∈ 𝓝 (γ t)) (hl : LipschitzOnWith K f s) :
    HasDerivAt (fun y => f (γ t + (y - t) • v)) d t := by
  let L : ℝ → E := fun y => γ t + (y - t) • v
  have Lt : L t = γ t := by simp [L]
  have hL : Continuous L := by dsimp [L]; fun_prop
  have eL : ∀ᶠ y in 𝓝 t, L y ∈ s := hL.continuousAt (by rwa [Lt])
  have eγ : ∀ᶠ y in 𝓝 t, γ y ∈ s := hγ.continuousAt hs
  have hO : (fun y => f (L y) - f (γ y)) =O[𝓝 t] (fun y => γ y - γ t - (y - t) • v) := by
    apply IsBigO.of_bound (K : ℝ)
    filter_upwards [eL, eγ] with y hy hy'
    have h := hl.dist_le_mul (L y) hy (γ y) hy'
    rw [dist_comm (L y) (γ y), dist_eq_norm, dist_eq_norm] at h
    have eq : γ y - L y = γ y - γ t - (y - t) • v := by dsimp [L]; abel
    simpa only [eq] using h
  have he := hO.trans_isLittleO hγ.isLittleO
  apply hasDerivAt_iff_isLittleO.2
  change (fun y => f (L y) - f (L t) - (y - t) • d) =o[𝓝 t] _
  rw [Lt]
  have eq : (fun y => f (L y) - f (γ t) - (y - t) • d) =
      (fun y => f (L y) - f (γ y)) + (fun y => (f ∘ γ) y - (f ∘ γ) t - (y - t) • d) := by
    funext y
    simp only [Pi.add_apply, Function.comp_apply]
    ring
  rw [eq]
  exact he.add hf.isLittleO

lemma convex_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ univ f) (x v : E) (t : ℝ) :
    ConvexOn ℝ univ (fun y : ℝ => f (x + (y - t) • v)) := by
  refine ⟨convex_univ, ?_⟩
  intro y z w hw p q hp hq hpq
  change f (x + (p • y + q • w - t) • v) ≤ _
  have H := hf.2 (mem_univ (x + (y - t) • v)) (mem_univ (x + (w - t) • v)) hp hq hpq
  have eq : p • (x + (y - t) • v) + q • (x + (w - t) • v) = x + (p • y + q • w - t) • v := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hpq, one_smul,
      smul_smul, smul_smul, ← add_smul]
    have h : p * (y - t) + q * (w - t) = p • y + q • w - t := by
      simp only [smul_eq_mul]
      nlinarith [congrArg (fun r : ℝ => r * t) hpq]
    rw [h]
  rw [← eq]
  exact H

lemma convex_deriv_limit {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {t d : ℝ} {D : ℕ → ℝ}
    (hc : ∀ i, ConvexOn ℝ univ (g i)) (hf : HasDerivAt f d t)
    (hg : ∀ i, HasDerivAt (g i) (D i) t)
    (hp : ∀ y, Tendsto (fun i => g i y) atTop (𝓝 (f y))) :
    Tendsto D atTop (𝓝 d) := by
  have hs := hasDerivAt_iff_tendsto_slope.1 hf
  have hsl (y : ℝ) : Tendsto (fun i => slope (g i) t y) atTop (𝓝 (slope f t y)) := by
    simpa only [slope_def_field] using ((hp y).sub (hp t)).div_const (y - t)
  have hleft : 𝓝[<] t ≤ 𝓝[≠] t := nhdsWithin_mono _ (by intro y hy; simpa using (ne_of_lt hy))
  have hright : 𝓝[>] t ≤ 𝓝[≠] t := nhdsWithin_mono _ (by intro y hy; simpa using (ne_of_gt hy))
  apply tendsto_order.2
  constructor
  · intro l hl
    have em : ∀ᶠ y in 𝓝[<] t, y ∈ Iio t := self_mem_nhdsWithin
    obtain ⟨y, hy, hyl⟩ := (em.and ((hs.mono_left hleft).eventually_const_lt hl)).exists
    filter_upwards [(hsl y).eventually_const_lt hyl] with i hi
    have hh := (hc i).slope_le_deriv (mem_univ y) (mem_univ t) hy (hg i).differentiableAt
    rw [(hg i).deriv, slope_comm] at hh
    exact hi.trans_le hh
  · intro r hr
    have em : ∀ᶠ y in 𝓝[>] t, y ∈ Ioi t := self_mem_nhdsWithin
    obtain ⟨y, hy, hyr⟩ := (em.and ((hs.mono_left hright).eventually_lt_const hr)).exists
    filter_upwards [(hsl y).eventually_lt_const hyr] with i hi
    have hh := (hc i).deriv_le_slope (mem_univ t) (mem_univ y) hy (hg i).differentiableAt
    rw [(hg i).deriv] at hh
    exact hh.trans_lt hi

lemma convex_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ univ f) : Continuous f := hf.locallyLipschitz.continuous

lemma convex_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ univ f) (r : ℝ) :
    ∃ K, LipschitzOnWith K f (ball 0 r) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) (r + 1)).exists_bound_of_continuousOn (convex_cont hf).continuousOn
  have h := (hf.subset (subset_univ (ball (0 : E) (r + 1))) (convex_ball _ _)).lipschitzOnWith_of_abs_le (ε := 1) zero_lt_one
    (M := M) (fun x hx => by simpa only [Real.norm_eq_abs] using hM x (le_of_lt hx))
  exact ⟨_, by simpa only [add_sub_cancel_right] using h⟩

lemma convex_lip_eventual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℕ → E → ℝ} {f : E → ℝ} (hc : ∀ i, ConvexOn ℝ univ (F i))
    (hf : Continuous f) (h : TendstoLocallyUniformly F f atTop) (r : ℝ) :
    ∃ K, ∀ᶠ i in atTop, LipschitzOnWith K (F i) (ball 0 r) := by
  have hcpt := isCompact_closedBall (0 : E) (r + 1)
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hf.continuousOn
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.1 h _ hcpt
  refine ⟨(2 * (M + 1) / 1).toNNReal, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu 1 zero_lt_one] with i hi
  have hL := ((hc i).subset (subset_univ (ball (0 : E) (r + 1))) (convex_ball _ _)).lipschitzOnWith_of_abs_le
    (ε := 1) zero_lt_one (M := M + 1) (fun x hx => by
      have hx' : x ∈ closedBall (0 : E) (r + 1) := le_of_lt hx
      have hd := hi x hx'
      have hb := hM x hx'
      rw [Real.dist_eq] at hd
      rw [Real.norm_eq_abs] at hb
      rw [show F i x = (F i x - f x) + f x by ring]
      have hh := abs_add_le (F i x - f x) (f x)
      linarith [abs_sub_comm (F i x) (f x)])
  simpa only [add_sub_cancel_right] using hL

lemma ae_Ioo {a b : ℝ} : ∀ᵐ x ∂(volume.restrict (Ioc a b)), x ∈ Ioo a b := by
  have he : ∀ᵐ x : ℝ ∂(volume.restrict (Ioc a b)), x ≠ b := by
    rw [ae_iff]
    simp
  filter_upwards [he, ae_restrict_mem measurableSet_Ioc] with x hn hx
  exact ⟨hx.1, lt_of_le_of_ne hx.2 hn⟩

lemma deriv_lip_bound {s : Set ℝ} {x : ℝ} {g : ℝ → ℝ} {K : ℝ≥0}
    (hs : s ∈ 𝓝 x) (hg : LipschitzOnWith K g s) : ‖deriv g x‖ ≤ (K : ℝ) := by
  by_cases hd : DifferentiableAt ℝ g x
  · have hn := (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).norm
    apply le_of_tendsto hn
    have hm : ∀ᶠ y in 𝓝[≠] x, y ∈ s := mem_nhdsWithin_of_mem_nhds hs
    have hne : ∀ᶠ y in 𝓝[≠] x, y ∈ ({x} : Set ℝ)ᶜ := self_mem_nhdsWithin
    filter_upwards [hm, hne] with y hy hy'
    have h := hg.dist_le_mul y hy x (mem_of_mem_nhds hs)
    rw [dist_eq_norm, dist_eq_norm] at h
    rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 (by simpa using hy')))]
    exact h
  · rw [deriv_zero_of_not_differentiableAt hd, norm_zero]
    exact K.coe_nonneg

lemma variation_deriv_bound {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : AbsolutelyContinuousOnInterval g a b) :
    eVariationOn g (Icc a b) ≤ ENNReal.ofReal (∫ x in a..b, ‖deriv g x‖) := by
  have hI := h.intervalIntegrable_deriv.norm
  apply iSup_le
  rintro ⟨n, u, hu, hm⟩
  have hI' : ∀ k < n, IntervalIntegrable (fun x => ‖deriv g x‖) volume (u k) (u (k+1)) := by
    intro k hk
    apply hI.mono_set
    rw [uIcc_of_le hab, uIcc_of_le (hu (Nat.le_succ _))]
    exact Icc_subset_Icc_left (hm k).1 |>.trans (Icc_subset_Icc_right (hm (k+1)).2)
  calc
    (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))) ≤
        ∑ i ∈ Finset.range n, ENNReal.ofReal (∫ x in u i..u (i+1), ‖deriv g x‖) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := hu (Nat.le_succ i)
      have ha : AbsolutelyContinuousOnInterval g (u i) (u (i+1)) := by
        apply h.mono
        rw [uIcc_of_le hab, uIcc_of_le hi']
        exact Icc_subset_Icc_left (hm i).1 |>.trans (Icc_subset_Icc_right (hm (i+1)).2)
      rw [edist_dist, dist_eq_norm, ← ha.integral_deriv_eq_sub]
      exact ENNReal.ofReal_le_ofReal (intervalIntegral.norm_integral_le_integral_norm hi')
    _ = ENNReal.ofReal (∫ x in u 0..u n, ‖deriv g x‖) := by
      rw [← ENNReal.ofReal_sum_of_nonneg, intervalIntegral.sum_integral_adjacent_intervals hI']
      exact fun i hi => intervalIntegral.integral_nonneg (hu (Nat.le_succ _)) (fun x _ => norm_nonneg _)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (intervalIntegral.integral_mono_interval (hm 0).1
          (hu (Nat.zero_le _)) (hm n).2 (Eventually.of_forall fun x => norm_nonneg _) hI)

lemma normIntegralLimit {g : ℕ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (K : ℝ)
    (hd : ∀ᶠ i in atTop, ∀ᵐ x ∂(volume.restrict (Ioc a b)), ‖deriv (g i) x‖ ≤ K)
    (hl : ∀ᵐ x ∂(volume.restrict (Ioc a b)), Tendsto (fun i => deriv (g i) x) atTop (𝓝 0)) :
    Tendsto (fun i => ENNReal.ofReal (∫ x in a..b, ‖deriv (g i) x‖)) atTop (𝓝 0) := by
  simp only [intervalIntegral.integral_of_le hab]
  have hd' : ∀ᶠ i in atTop, ∀ᵐ x ∂(volume.restrict (Ioc a b)), ‖‖deriv (g i) x‖‖ ≤ K := by
    simpa only [norm_norm] using hd
  have H := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => K)
    (F := fun i x => ‖deriv (g i) x‖) (f := fun _ => (0 : ℝ))
    (Eventually.of_forall fun i => ((measurable_deriv (g i)).norm).aestronglyMeasurable)
    hd' (integrable_const K) (hl.mono fun x hx => by simpa using hx.norm)
  simpa only [integral_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal H

def heightLift {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (g : ℝ → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) (WithLp.ofLp (γ t)) (g t))

lemma lift_split {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (g h : ℝ → ℝ) :
    heightLift γ g = heightLift γ h + heightLift 0 (g - h) := by
  funext t
  apply WithLp.ofLp_injective 2
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [heightLift, Pi.sub_apply]
  · simp [heightLift]

lemma vert_dist {n : ℕ} (g : ℝ → ℝ) (x y : ℝ) :
    dist (heightLift (n := n) 0 g x) (heightLift (n := n) 0 g y) = dist (g x) (g y) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
  simp [heightLift]

lemma variation_add_bound {E : Type*} [NormedAddCommGroup E] (p q : ℝ → E) (s : Set ℝ) :
    eVariationOn (p + q) s ≤ eVariationOn p s + eVariationOn q s := by
  apply iSup_le
  rintro ⟨k, u, hu, hm⟩
  calc
    _ ≤ ∑ i ∈ Finset.range k, (edist (p (u (i+1))) (p (u i)) + edist (q (u (i+1))) (q (u i))) := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [Pi.add_apply]
      exact edist_add_add_le _ _ _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (eVariationOn.sum_le hu hm) (eVariationOn.sum_le hu hm)

lemma lift_delta {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (g h : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (heightLift γ g) s ≤ eVariationOn (heightLift γ h) s + eVariationOn (g - h) s := by
  rw [lift_split γ g h]
  refine (variation_add_bound _ _ _).trans (add_le_add_right ?_ _)
  apply iSup_le
  rintro ⟨k, u, hu, hm⟩
  simp_rw [edist_dist, vert_dist, ← edist_dist]
  exact eVariationOn.sum_le hu hm

lemma variation_swap (g h : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (g - h) s = eVariationOn (h - g) s := by
  have e : h - g = -(g - h) := by funext x; simp
  rw [e]
  simp only [eVariationOn, Pi.neg_apply, edist_neg_neg]

lemma lift_limit {n : ℕ} {a b : ℝ} (hab : a ≤ b) (γ : ℝ → EuclideanSpace ℝ (Fin n))
    {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {K : ℝ≥0}
    (hAC : ∀ i, AbsolutelyContinuousOnInterval (g i - f) a b)
    (hb : ∀ᶠ i in atTop, LipschitzOnWith K (g i - f) (Icc a b))
    (hd : ∀ᵐ x ∂(volume.restrict (Ioc a b)), Tendsto (fun i => deriv (g i - f) x) atTop (𝓝 0)) :
    Tendsto (fun i => eVariationOn (heightLift γ (g i)) (Icc a b)) atTop
      (𝓝 (eVariationOn (heightLift γ f) (Icc a b))) := by
  let V := eVariationOn (heightLift γ f) (Icc a b)
  let W i := eVariationOn (heightLift γ (g i)) (Icc a b)
  let R i := ENNReal.ofReal (∫ x in a..b, ‖deriv (g i - f) x‖)
  have hR : Tendsto R atTop (𝓝 0) := normIntegralLimit hab (K : ℝ)
    (hb.mono fun i hi => ae_Ioo.mono fun x hx => deriv_lip_bound (Icc_mem_nhds hx.1 hx.2) hi) hd
  have h1 (i : ℕ) : W i ≤ V + R i := (lift_delta _ _ _ _).trans
    (add_le_add_right (variation_deriv_bound hab (hAC i)) _)
  have h2 (i : ℕ) : V ≤ W i + R i := by
    apply (lift_delta γ f (g i) (Icc a b)).trans
    rw [variation_swap f (g i)]
    exact add_le_add_right (variation_deriv_bound hab (hAC i)) _
  have hconst (v : ℝ≥0∞) : Tendsto (fun i => v + R i) atTop (𝓝 v) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := v)).add hR
  change Tendsto W atTop (𝓝 V)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro l hl
    filter_upwards [(hconst l).eventually_lt_const hl] with i hi
    by_contra! hc
    exact (not_lt_of_ge ((h2 i).trans (add_le_add_left hc _))) hi
  · intro r hr
    filter_upwards [(hconst V).eventually_lt_const hr] with i hi
    exact (h1 i).trans_lt hi

end OMA.S_mo_397004

open OMA.S_mo_397004

theorem OMA.solution : type_of% @OMA.S_mo_397004.main := by
  intro n a b hab γ F f hγ hc h
  have hp (x : EuclideanSpace ℝ (Fin n)) : Tendsto (fun i => F i x) atTop (𝓝 (f x)) :=
    h.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  have hf := limit_convex hc hp
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ.continuousOn
  let r := C + 1
  have hm : MapsTo γ (Icc a b) (ball 0 r) := fun x hx => by
    rw [mem_ball, dist_zero_right]
    exact (hC x hx).trans_lt (lt_add_one C)
  obtain ⟨L, hL⟩ := hγ.exists_lipschitzOnWith (by simp) (convex_Icc a b) isCompact_Icc
  obtain ⟨K, hK⟩ := convex_lip_eventual hc (convex_cont hf) h r
  obtain ⟨Kf, hKf⟩ := convex_lip hf r
  choose Ki hKi using fun i => convex_lip (hc i) r
  let g i := F i ∘ γ
  let q := f ∘ γ
  have hgL (i : ℕ) : LipschitzOnWith (Ki i * L) (g i) (Icc a b) := (hKi i).comp hL hm
  have hqL : LipschitzOnWith (Kf * L) q (Icc a b) := hKf.comp hL hm
  have hACg (i : ℕ) : AbsolutelyContinuousOnInterval (g i) a b := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := Ki i * L)
    rw [uIcc_of_le hab]
    exact hgL i
  have hACq : AbsolutelyContinuousOnInterval q a b := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := Kf * L)
    rw [uIcc_of_le hab]
    exact hqL
  have hbound : ∀ᶠ i in atTop, LipschitzOnWith (K * L + Kf * L) (g i - q) (Icc a b) :=
    hK.mono fun i hi => (hi.comp hL hm).sub hqL
  have hgAE : ∀ᵐ x ∂(volume.restrict (Ioc a b)), ∀ i, x ∈ uIcc a b → DifferentiableAt ℝ (g i) x :=
    ae_all_iff.2 fun i => ae_restrict_of_ae (hACg i).ae_differentiableAt
  have hqAE := ae_restrict_of_ae (s := Ioc a b) hACq.ae_differentiableAt
  have hd : ∀ᵐ x ∂(volume.restrict (Ioc a b)), Tendsto (fun i => deriv (g i - q) x) atTop (𝓝 0) := by
    filter_upwards [ae_Ioo (a := a) (b := b), hgAE, hqAE] with x hx hxg hxq
    have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2.le⟩
    have hx'' : x ∈ uIcc a b := by rwa [uIcc_of_le hab]
    have hγx := ((hγ.differentiableOn (by simp) x hx').differentiableAt (Icc_mem_nhds hx.1 hx.2)).hasDerivAt
    have hs := isOpen_ball.mem_nhds (hm hx')
    have hqt := tangent_deriv hγx (hxq hx'').hasDerivAt hs hKf
    have hgt (i : ℕ) := tangent_deriv hγx (hxg i hx'').hasDerivAt hs (hKi i)
    have hl : Tendsto (fun i => deriv (g i) x) atTop (𝓝 (deriv q x)) :=
      convex_deriv_limit (fun i => convex_line (hc i) _ _ _) hqt hgt (fun y => hp _)
    have he (i : ℕ) : deriv (g i - q) x = deriv (g i) x - deriv q x :=
      ((hxg i hx'').hasDerivAt.sub (hxq hx'').hasDerivAt).deriv
    simpa only [he, sub_self] using hl.sub (tendsto_const_nhds (x := deriv q x))
  exact lift_limit hab γ (fun i => (hACg i).sub hACq) hbound hd
