import OMAStatements.S_mo_445584

open MeasureTheory Metric Set Filter
open scoped ContDiff Topology
namespace LocalPower

lemma quadratic_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (Q : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ)
    (hQ : ∀ x : E, x ≠ 0 → 0 < Q (fun _ => x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ^ 2 ≤ Q (fun _ => x) := by
  have hn (x : E) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp [norm_smul, inv_mul_cancel₀ hp.ne']
  have hzero : Q (fun _ => 0) = 0 := Q.map_coord_zero 0 rfl
  by_cases hs : (sphere (0 : E) 1).Nonempty
  · have hc : Continuous (fun x : E => Q (fun _ => x)) :=
      Q.cont.comp (continuous_pi fun _ => continuous_id)
    obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hs hc.continuousOn
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    refine ⟨Q (fun _ => y), hQ y hy0, ?_⟩
    intro x
    by_cases hx : x = 0
    · simp [hx, hzero]
    have h := hmin (hn x hx)
    have he : ‖x‖ • (‖x‖⁻¹ • x) = x := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    calc
      Q (fun _ => y) * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 * Q (fun _ => ‖x‖⁻¹ • x) := by
        rw [mul_comm (Q (fun _ => y))]
        exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = Q (fun _ => x) := by
        simpa [Finset.prod_const, smul_eq_mul, he] using
          (Q.map_smul_univ (fun _ => ‖x‖) (fun _ => ‖x‖⁻¹ • x)).symm
  · refine ⟨1, zero_lt_one, fun x => ?_⟩
    have hx : x = 0 := by
      by_contra h
      exact hs ⟨_, hn x h⟩
    simp [hx, hzero]

lemma growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f (ball 0 1))
    (hf0 : 0 ≤ f 0) (hder : fderiv ℝ f 0 = 0) {c : ℝ} (hc : 0 < c)
    (hq : ∀ x : E, c * ‖x‖ ^ 2 ≤ iteratedFDeriv ℝ 2 f 0 (fun _ => x)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ x ∈ ball (0 : E) r, (c / 4) * ‖x‖ ^ 2 ≤ f x := by
  have hs (y : E) (hy : y ∈ ball (0 : E) 1) : ContDiffAt ℝ ∞ f y :=
    hf.contDiffAt (isOpen_ball.mem_nhds hy)
  have htwo : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hC (y : E) (hy : y ∈ ball (0 : E) 1) : ContinuousAt (iteratedFDeriv ℝ 2 f) y :=
    (hs y hy).continuousAt_iteratedFDeriv htwo
  have ht : ∀ᶠ y in 𝓝 (0 : E), ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 f 0‖ < c / 2 := by
    have h : ContinuousAt (fun y => ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 f 0‖) 0 :=
      ((hC 0 (by simp)).sub continuousAt_const).norm
    exact h.eventually_lt (g := fun _ => c / 2) continuousAt_const (by simpa using half_pos hc)
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _, ?_⟩
  intro x hx
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖t • x‖ < min r 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hn : ‖x‖ < min r 1 := by simpa using hx
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hn
  have hs' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • x ∈ ball (0 : E) 1 :=
    mem_ball_zero_iff.mpr ((hseg t ht).trans_le (min_le_right _ _))
  let g (t : ℝ) : ℝ := iteratedFDeriv ℝ 2 f (t • x) (fun _ => x)
  have hg : ContinuousOn g (Icc (0 : ℝ) 1) := by
    intro t ht
    have h := (hC (t • x) (hs' t ht)).comp (x := t) (continuous_id.smul continuous_const).continuousAt
    exact ((continuous_eval_const (fun _ : Fin 2 => x)).continuousAt.comp h).continuousWithinAt
  have hlow (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (c / 2) * ‖x‖ ^ 2 ≤ g t := by
    have hb := hR (mem_ball_zero_iff.mpr ((hseg t ht).trans_le (min_le_left _ _)))
    have hop := (iteratedFDeriv ℝ 2 f (t • x) - iteratedFDeriv ℝ 2 f 0).le_opNorm (fun _ => x)
    have hh : |g t - iteratedFDeriv ℝ 2 f 0 (fun _ => x)| ≤ (c / 2) * ‖x‖ ^ 2 := by
      refine (show |g t - iteratedFDeriv ℝ 2 f 0 (fun _ => x)| ≤ _ from hop).trans ?_
      simpa [Finset.prod_const] using mul_le_mul_of_nonneg_right hb.le (sq_nonneg ‖x‖)
    linarith [(abs_le.mp hh).1, hq x]
  have hc' : ContinuousOn (fun t : ℝ => 1 - t) (Icc (0 : ℝ) 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have hle := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
    ((hc'.mul continuousOn_const).intervalIntegrable_of_Icc (by norm_num))
    ((hc'.mul hg).intervalIntegrable_of_Icc (by norm_num))
    (fun t ht => mul_le_mul_of_nonneg_left (hlow t ht) (sub_nonneg.mpr ht.2))
  change (∫ t : ℝ in 0..1, (1 - t) * ((c / 2) * ‖x‖ ^ 2)) ≤
    (∫ t : ℝ in 0..1, (1 - t) * g t) at hle
  have hi : (∫ t : ℝ in 0..1, (1 - t)) = 1 / 2 := by
    rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun t => t)
      intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
      intervalIntegral.integral_const, integral_id]
    norm_num
  rw [intervalIntegral.integral_mul_const, hi] at hle
  have he := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := (0 : E)) (y := x) (n := 1)
    (fun t ht => by
      rw [zero_add]
      apply (hs (t • x) (hs' t ht)).of_le
      rw [Nat.cast_one]
      exact WithTop.coe_le_coe.mpr (show (1 : ℕ∞) + 1 ≤ ⊤ from le_top))
  have he' : f x = f 0 + ∫ t : ℝ in 0..1, (1 - t) * g t := by
    simpa [Finset.sum_range_succ, hder, smul_eq_mul, g] using he
  nlinarith only [hle, hf0, he']

lemma integrate_growth {d : ℕ} {a r c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : 0 < a) (had : a < d / 2) (hc : 0 < c)
    (hf : ContinuousOn f (ball 0 r))
    (hq : ∀ x ∈ ball 0 r, c * ‖x‖ ^ 2 ≤ f x) :
    IntegrableOn (fun x => f x ^ (-a)) (ball 0 r) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  have hd : 1 ≤ Module.finrank ℝ E := by
    have hd' : (0 : ℝ) < d := by linarith
    rw [finrank_euclideanSpace_fin]
    exact Nat.succ_le_of_lt (by exact_mod_cast hd')
  let : Nontrivial E := Module.finrank_pos_iff.mp hd
  have hp : 2 * a < (Module.finrank ℝ E : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    linarith
  let G := fun x : E => c ^ (-a) * ‖x‖ ^ (-(2 * a))
  have hGn (x : E) : 0 ≤ G x := mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hb : IntegrableOn G (ball 0 r) volume := by
    have hG : Measurable G := measurable_const.mul (continuous_norm.measurable.pow_const _)
    refine integrableOn_ball_of_norm_le_rpow hd (C := c ^ (-a)) hp ?_ hG.aestronglyMeasurable
    exact Eventually.of_forall (fun x => (Real.norm_of_nonneg (hGn x)).le)
  refine hb.mono' ((hf.aemeasurable isOpen_ball.measurableSet).pow_const _).aestronglyMeasurable ?_
  have h0 : ∀ᵐ x : E ∂(volume : Measure E).restrict (ball 0 r), x ≠ 0 := by
    rw [ae_iff, show {x : E | ¬ x ≠ 0} = {0} by ext x; simp]
    exact measure_singleton _
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) isOpen_ball.measurableSet, h0] with x hx hx0
  have hpos : 0 < c * ‖x‖ ^ 2 := mul_pos hc (pow_pos (norm_pos_iff.mpr hx0) _)
  change ‖f x ^ (-a)‖ ≤ G x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos.le.trans (hq x hx)) _)]
  calc
    f x ^ (-a) ≤ (c * ‖x‖ ^ 2) ^ (-a) := Real.rpow_le_rpow_of_nonpos hpos (hq x hx) (by linarith)
    _ = G x := by
      dsimp [G]
      rw [Real.mul_rpow hc.le (sq_nonneg _), ← Real.rpow_natCast_mul (norm_nonneg x)]
      congr 2
      push_cast
      ring

lemma away {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {a : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball 0 1))
    (hnon : ∀ x ∈ ball 0 1, 0 ≤ f x)
    (hcrit : ∀ x ∈ ball 0 1, x ≠ 0 → fderiv ℝ f x ≠ 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball 0 1) (hx0 : x ≠ 0) :
    IntegrableAtFilter (fun y => f y ^ (-a)) (𝓝[ball 0 1] x) volume := by
  have hp : ∀ y ∈ ball 0 1 \ ({0} : Set (EuclideanSpace ℝ (Fin d))), f y ≠ 0 := by
    intro y hy h0
    have hm : IsLocalMin f y := eventually_of_mem (isOpen_ball.mem_nhds hy.1) (fun z hz => by
      rw [h0]
      exact hnon z hz)
    exact hcrit y hy.1 (by simpa using hy.2) hm.fderiv_eq_zero
  have ho : IsOpen (ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hx' : x ∈ ball 0 1 \ ({0} : Set (EuclideanSpace ℝ (Fin d))) := ⟨hx, hx0⟩
  have hc := (hf.continuousOn.mono (sdiff_subset (t := ({0} : Set (EuclideanSpace ℝ (Fin d)))))).rpow_const
    (p := -a) (fun y hy => Or.inl (hp y hy))
  have hi := hc.integrableAt_nhdsWithin (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) ho.measurableSet hx'
  rwa [ho.nhdsWithin_eq hx', ← isOpen_ball.nhdsWithin_eq hx] at hi

end LocalPower

theorem OMA.solution : type_of% @OMA.S_mo_445584.main := by
  intro d a f ha had hf hnon hmin hcrit hess x hx
  by_cases h : x = 0
  · subst x
    have hm : IsLocalMin f 0 := eventually_of_mem (isOpen_ball.mem_nhds hx) (fun y hy => hmin y hy)
    obtain ⟨c, hc, hq⟩ := LocalPower.quadratic_min (iteratedFDeriv ℝ 2 f 0) (fun v hv => by
      rw [iteratedFDeriv_two_apply]
      exact hess v hv)
    obtain ⟨r, hr, hr1, hg⟩ := LocalPower.growth hf (hnon 0 hx) hm.fderiv_eq_zero hc hq
    have hi := LocalPower.integrate_growth ha had (by positivity : 0 < c / 4)
      (hf.continuousOn.mono (ball_subset_ball hr1)) hg
    rw [isOpen_ball.nhdsWithin_eq hx]
    exact ⟨ball 0 r, ball_mem_nhds _ hr, hi⟩
  · exact LocalPower.away hf hnon hcrit hx h
