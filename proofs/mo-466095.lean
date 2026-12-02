import OMAStatements.S_mo_466095
import Mathlib

namespace OMA.S_mo_466095

open Filter Topology

private structure PairM where
  a : ℕ
  b : ℕ
deriving DecidableEq

private instance : CommMonoid PairM where
  mul x y := ⟨x.a + y.a, x.b + y.b⟩
  one := ⟨0, 0⟩
  mul_assoc x y z := by
    change PairM.mk ((x.a + y.a) + z.a) ((x.b + y.b) + z.b) =
      PairM.mk (x.a + (y.a + z.a)) (x.b + (y.b + z.b))
    rw [add_assoc, add_assoc]
  one_mul x := by
    change PairM.mk (0 + x.a) (0 + x.b) = x
    cases x; simp
  mul_one x := by
    change PairM.mk (x.a + 0) (x.b + 0) = x
    cases x; simp
  mul_comm x y := by
    change PairM.mk (x.a + y.a) (x.b + y.b) = PairM.mk (y.a + x.a) (y.b + x.b)
    rw [add_comm x.a, add_comm x.b]

private instance : Infinite PairM :=
  Infinite.of_injective (fun n : ℕ => (⟨n, 0⟩ : PairM)) (fun _ _ h => by injection h)

private def pairEquiv : PairM ≃ ℕ where
  toFun m := Nat.pair m.a m.b
  invFun n := ⟨(Nat.unpair n).1, (Nat.unpair n).2⟩
  left_inv m := by cases m; simp
  right_inv n := Nat.pair_unpair n

private instance : LinearOrder PairM :=
  LinearOrder.lift' pairEquiv pairEquiv.injective

private def pairOrderIso : PairM ≃o ℕ where
  toEquiv := pairEquiv
  map_rel_iff' := Iff.rfl

private def phiZW (z w : ℂ) : PairM →* ℂ where
  toFun m := z ^ m.a * w ^ m.b
  map_one' := by change z ^ 0 * w ^ 0 = 1; simp
  map_mul' x y := by
    change z ^ (x.a + y.a) * w ^ (x.b + y.b) = (z ^ x.a * w ^ x.b) * (z ^ y.a * w ^ y.b)
    rw [pow_add, pow_add]
    ring

private def Phi : Set (PairM →* ℂ) :=
  {φ | ∃ z w : ℂ, φ = phiZW z w}

private def mkPhi (z w : ℂ) : ↥Phi :=
  ⟨phiZW z w, z, w, rfl⟩

private lemma continuous_mkPhi :
    @Continuous (ℂ × ℂ) ↥Phi inferInstance (ptTop Phi) (fun p => mkPhi p.1 p.2) := by
  rw [ptTop, continuous_induced_rng, continuous_pi_iff]
  intro m
  change Continuous (fun p : ℂ × ℂ => p.1 ^ m.a * p.2 ^ m.b)
  fun_prop

private lemma psum_symm (f : PairM → ℂ) (φ : PairM →* ℂ) (n : ℕ) :
    psum f φ (pairEquiv.symm n) =
      ∑ k ∈ Finset.range (n + 1), f (pairEquiv.symm k) * φ (pairEquiv.symm k) := by
  rw [psum]
  have hset : Set.Iic (pairEquiv.symm n) =
      ((Finset.range (n + 1)).map pairEquiv.symm.toEmbedding : Set PairM) := by
    ext m
    simp only [Set.mem_Iic, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    constructor
    · intro hm
      refine ⟨pairEquiv m, ?_, pairEquiv.symm_apply_apply m⟩
      have hle : pairEquiv m ≤ n := by
        simpa [pairOrderIso] using pairOrderIso.monotone hm
      omega
    · rintro ⟨k, hk, rfl⟩
      show pairEquiv (pairEquiv.symm k) ≤ pairEquiv (pairEquiv.symm n)
      simp only [Equiv.apply_symm_apply]
      omega
  rw [hset, finsum_mem_coe_finset, Finset.sum_map]
  rfl

private lemma seriesTo_iff (f : PairM → ℂ) (φ : PairM →* ℂ) (s : ℂ) :
    SeriesTo f φ s ↔
      Tendsto (fun n : ℕ =>
        ∑ k ∈ Finset.range (n + 1), f (pairEquiv.symm k) * φ (pairEquiv.symm k))
        atTop (𝓝 s) := by
  constructor
  · intro h
    have hcomp := h.comp pairOrderIso.symm.tendsto_atTop
    exact hcomp.congr (fun n => psum_symm f φ n)
  · intro h
    have hcomp := h.comp pairOrderIso.tendsto_atTop
    refine hcomp.congr (fun m => ?_)
    have hm := psum_symm f φ (pairEquiv m)
    simpa [pairOrderIso] using hm.symm

private lemma seriesTo_of_summable {f : PairM → ℂ} {φ : PairM →* ℂ}
    (hsum : Summable (fun m : PairM => f m * φ m)) :
    SeriesTo f φ (∑' m : PairM, f m * φ m) := by
  rw [seriesTo_iff]
  have hsum_nat : Summable (fun k : ℕ => f (pairEquiv.symm k) * φ (pairEquiv.symm k)) :=
    (Equiv.summable_iff pairEquiv.symm).2 hsum
  have htsum : (∑' k : ℕ, f (pairEquiv.symm k) * φ (pairEquiv.symm k)) =
      ∑' m : PairM, f m * φ m :=
    Equiv.tsum_eq pairEquiv.symm (fun m => f m * φ m)
  rw [← htsum]
  exact hsum_nat.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private lemma exists_bound_of_seriesTo {f : PairM → ℂ} {φ : PairM →* ℂ} {s : ℂ}
    (h : SeriesTo f φ s) : ∃ B : ℝ, 0 ≤ B ∧ ∀ m : PairM, ‖f m * φ m‖ ≤ B := by
  rw [seriesTo_iff] at h
  set g : ℕ → ℂ := fun k => f (pairEquiv.symm k) * φ (pairEquiv.symm k)
  have ht0 : Tendsto (fun k => g (k + 1)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k => (∑ i ∈ Finset.range (k + 2), g i) -
        ∑ i ∈ Finset.range (k + 1), g i) atTop (𝓝 (s - s)) :=
      (h.comp (tendsto_add_atTop_nat 1)).sub h
    rw [sub_self] at hsub
    refine hsub.congr (fun k => ?_)
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hbd_tail : ∃ N : ℕ, ∀ k ≥ N, ‖g (k + 1)‖ ≤ 1 := by
    have hmem : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 zero_lt_one
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht0.eventually hmem)
    exact ⟨N, fun k hk => le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hN k hk)⟩
  obtain ⟨N, hN⟩ := hbd_tail
  let B : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
    (fun k => ‖g k‖))
  refine ⟨B, le_trans zero_le_one (le_max_left _ _), fun m => ?_⟩
  have hm : f m * φ m = g (pairEquiv m) := by simp [g]
  rw [hm]
  by_cases hlt : pairEquiv m < N + 1
  · exact le_trans (Finset.le_sup' (fun k => ‖g k‖) (Finset.mem_range.2 hlt)) (le_max_right _ _)
  · obtain ⟨k, hk⟩ : ∃ k, pairEquiv m = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [hk]
    exact le_trans (hN k (by omega)) (le_max_left _ _)

private lemma exists_larger_in_ball (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ z₁ : ℂ, ‖z₁ - z₀‖ < r ∧ ‖z₀‖ < ‖z₁‖ := by
  by_cases hz0 : z₀ = 0
  · refine ⟨((r / 2 : ℝ) : ℂ), ?_, ?_⟩
    · simp only [hz0, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith
    · simp only [hz0, norm_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_pos hr
  · have hpos : 0 < ‖z₀‖ := norm_pos_iff.2 hz0
    let c : ℝ := r / (2 * ‖z₀‖)
    have hc : 0 < c := div_pos hr (by positivity)
    refine ⟨(((1 + c : ℝ) : ℂ) * z₀), ?_, ?_⟩
    · have hsub : (((1 + c : ℝ) : ℂ) * z₀) - z₀ = ((c : ℂ) * z₀) := by push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      have : c * ‖z₀‖ = r / 2 := by
        dsimp [c]; field_simp [hpos.ne']
      linarith
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith

private lemma power_series_eq_zero_of_ball {c : ℕ → ℂ} {R B : ℝ} {z₀ : ℂ} {r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hz₀ : ‖z₀‖ < R)
    (hbd : ∀ n : ℕ, ‖c n‖ * R ^ n ≤ B)
    (hzero : ∀ z ∈ Metric.ball z₀ r, (∑' n : ℕ, c n * z ^ n) = 0) :
    ∀ n : ℕ, c n = 0 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (c n)
  have hnorm_p : ∀ n : ℕ, ‖p n‖ = ‖c n‖ := fun n =>
    ContinuousMultilinearMap.norm_mkPiRing (c n)
  have hrad : ENNReal.ofReal R ≤ p.radius := by
    refine p.le_radius_of_bound (max B 0) (fun n => ?_)
    rw [hnorm_p n, Real.coe_toNNReal R hR.le]
    exact le_trans (hbd n) (le_max_left _ _)
  have hrad_pos : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.2 hR
  have hfps : HasFPowerSeriesOnBall p.sum p 0 (ENNReal.ofReal R) :=
    (p.hasFPowerSeriesOnBall (lt_of_lt_of_le hrad_pos hrad)).mono hrad_pos hrad
  have hpsum_eq : ∀ z : ℂ, p.sum z = ∑' n : ℕ, c n * z ^ n := by
    intro z
    rw [FormalMultilinearSeries.sum]
    congr 1
    ext n
    simp [p, ContinuousMultilinearMap.mkPiRing_apply, mul_comm]
  have hball_eq : Metric.eball (0 : ℂ) (ENNReal.ofReal R) = Metric.ball (0 : ℂ) R := by
    ext z
    rw [Metric.mem_eball, Metric.mem_ball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hR]
  have han : AnalyticOnNhd ℂ p.sum (Metric.ball 0 R) := by
    rw [← hball_eq]
    exact hfps.analyticOnNhd
  have hev : p.sum =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
    rw [hpsum_eq z]
    exact hzero z hz
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, dist_zero_right] using hz₀
  have hall : Set.EqOn p.sum 0 (Metric.ball 0 R) :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) R).isPreconnected hz₀_mem hev
  have hev0 : p.sum =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with z hz
    exact hall hz
  have hfps0 : HasFPowerSeriesAt (0 : ℂ → ℂ) p 0 :=
    hfps.hasFPowerSeriesAt.congr hev0
  have hzero_fps : HasFPowerSeriesAt (0 : ℂ → ℂ) (0 : FormalMultilinearSeries ℂ ℂ ℂ) 0 := by
    have h0 : HasFPowerSeriesOnBall (0 : FormalMultilinearSeries ℂ ℂ ℂ).sum
        (0 : FormalMultilinearSeries ℂ ℂ ℂ) 0 (0 : FormalMultilinearSeries ℂ ℂ ℂ).radius :=
      (0 : FormalMultilinearSeries ℂ ℂ ℂ).hasFPowerSeriesOnBall
        (by simp : (0 : ENNReal) < (0 : FormalMultilinearSeries ℂ ℂ ℂ).radius)
    have hsum0 : (0 : FormalMultilinearSeries ℂ ℂ ℂ).sum = (0 : ℂ → ℂ) := by
      ext z; simp [FormalMultilinearSeries.sum]
    rw [hsum0] at h0
    exact h0.hasFPowerSeriesAt
  have hpeq : p = 0 := hfps0.eq_formalMultilinearSeries hzero_fps
  intro n
  have hn := congrFun (congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => (q n : (Fin n → ℂ) → ℂ)) hpeq)
    (fun _ => 1)
  simpa [p, ContinuousMultilinearMap.mkPiRing_apply] using hn

private lemma isGFS_Phi : IsGFS Phi := by
  refine ⟨InvImage.wf pairEquiv wellFounded_lt, ?_, ⟨phiZW 0 0, 0, 0, rfl⟩, ?_⟩
  · intro a b
    have hsub : Set.Icc a b ⊆ pairEquiv ⁻¹' Set.Icc (pairEquiv a) (pairEquiv b) := by
      intro x hx
      exact ⟨hx.1, hx.2⟩
    exact ((Set.finite_Icc (pairEquiv a) (pairEquiv b)).preimage pairEquiv.injective.injOn).subset hsub
  · intro f U hUopen hUne hUzero
    obtain ⟨φ₀, hφ₀U⟩ := hUne
    obtain ⟨z₀, w₀, hφ₀eq⟩ := φ₀.2
    have hpre_open : IsOpen ((fun p : ℂ × ℂ => mkPhi p.1 p.2) ⁻¹' U) :=
      @Continuous.isOpen_preimage _ _ inferInstance (ptTop Phi) _ continuous_mkPhi U hUopen
    have hmem0 : (z₀, w₀) ∈ (fun p : ℂ × ℂ => mkPhi p.1 p.2) ⁻¹' U := by
      have hmk : mkPhi z₀ w₀ = φ₀ := Subtype.ext hφ₀eq.symm
      simpa [Set.mem_preimage, hmk] using hφ₀U
    rw [Metric.isOpen_iff] at hpre_open
    obtain ⟨r, hr, hball⟩ := hpre_open (z₀, w₀) hmem0
    obtain ⟨z₁, hz₁_ball, hz₁_lt⟩ := exists_larger_in_ball z₀ hr
    obtain ⟨w₁, hw₁_ball, hw₁_lt⟩ := exists_larger_in_ball w₀ hr
    have hz₁_pos : 0 < ‖z₁‖ := lt_of_le_of_lt (norm_nonneg z₀) hz₁_lt
    have hw₁_pos : 0 < ‖w₁‖ := lt_of_le_of_lt (norm_nonneg w₀) hw₁_lt
    have hzw₁_mem : mkPhi z₁ w₁ ∈ U := by
      have hmem : (z₁, w₁) ∈ Metric.ball (z₀, w₀) r := by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (by simpa [dist_eq_norm] using hz₁_ball) (by simpa [dist_eq_norm] using hw₁_ball)
      exact hball hmem
    obtain ⟨B, hB0, hB⟩ := exists_bound_of_seriesTo (hUzero (mkPhi z₁ w₁) hzw₁_mem)
    have hterm_bd : ∀ a b : ℕ, ‖f ⟨a, b⟩‖ * ‖z₁‖ ^ a * ‖w₁‖ ^ b ≤ B := by
      intro a b
      have h1 := hB ⟨a, b⟩
      simpa [mkPhi, phiZW, norm_mul, norm_pow, mul_assoc] using h1
    let r' : ℝ := min r (min (‖z₁‖ - ‖z₀‖) (‖w₁‖ - ‖w₀‖))
    have hr' : 0 < r' := lt_min hr (lt_min (sub_pos.2 hz₁_lt) (sub_pos.2 hw₁_lt))
    have hsum_inner : ∀ w : ℂ, ‖w‖ < ‖w₁‖ → ∀ a : ℕ,
        Summable (fun b : ℕ => ‖f ⟨a, b⟩ * w ^ b‖) := by
      intro w hw a
      have hq : 0 ≤ ‖w‖ / ‖w₁‖ := div_nonneg (norm_nonneg w) hw₁_pos.le
      have hq1 : ‖w‖ / ‖w₁‖ < 1 := (div_lt_one hw₁_pos).2 hw
      have hgeom : Summable (fun b : ℕ => (B / ‖z₁‖ ^ a) * (‖w‖ / ‖w₁‖) ^ b) :=
        (summable_geometric_of_lt_one hq hq1).mul_left _
      refine Summable.of_nonneg_of_le (fun b => norm_nonneg _) (fun b => ?_) hgeom
      have hz1a : 0 < ‖z₁‖ ^ a := pow_pos hz₁_pos a
      have hw1b : 0 < ‖w₁‖ ^ b := pow_pos hw₁_pos b
      have h1 := hterm_bd a b
      rw [norm_mul, norm_pow, div_pow]
      have h2 : ‖f ⟨a, b⟩‖ * ‖w‖ ^ b * (‖z₁‖ ^ a * ‖w₁‖ ^ b) =
          (‖f ⟨a, b⟩‖ * ‖z₁‖ ^ a * ‖w₁‖ ^ b) * ‖w‖ ^ b := by ring
      have h3 : (‖f ⟨a, b⟩‖ * ‖z₁‖ ^ a * ‖w₁‖ ^ b) * ‖w‖ ^ b ≤ B * ‖w‖ ^ b :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg w) b)
      have h4 : (B / ‖z₁‖ ^ a) * (‖w‖ ^ b / ‖w₁‖ ^ b) * (‖z₁‖ ^ a * ‖w₁‖ ^ b) = B * ‖w‖ ^ b := by
        field_simp [hz1a.ne', hw1b.ne']
      nlinarith [mul_pos hz1a hw1b]
    have hsum_pair : ∀ z w : ℂ, ‖z‖ < ‖z₁‖ → ‖w‖ < ‖w₁‖ →
        Summable (fun m : PairM => f m * phiZW z w m) := by
      intro z w hz hw
      have hq_z : ‖z‖ / ‖z₁‖ < 1 := (div_lt_one hz₁_pos).2 hz
      have hq_w : ‖w‖ / ‖w₁‖ < 1 := (div_lt_one hw₁_pos).2 hw
      have hprod : Summable (fun p : ℕ × ℕ => B * ((‖z‖ / ‖z₁‖) ^ p.1 * (‖w‖ / ‖w₁‖) ^ p.2)) :=
        ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hz₁_pos.le) hq_z).mul_of_nonneg
          (summable_geometric_of_lt_one (div_nonneg (norm_nonneg w) hw₁_pos.le) hq_w)
          (fun _ => by positivity) (fun _ => by positivity)).mul_left B
      let e : PairM ≃ ℕ × ℕ :=
        { toFun := fun m => (m.a, m.b)
          invFun := fun p => ⟨p.1, p.2⟩
          left_inv := fun m => by cases m; rfl
          right_inv := fun p => by cases p; rfl }
      refine Summable.of_norm ?_
      rw [← Equiv.summable_iff e.symm]
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hprod
      have hz1p : 0 < ‖z₁‖ ^ p.1 := pow_pos hz₁_pos p.1
      have hw1p : 0 < ‖w₁‖ ^ p.2 := pow_pos hw₁_pos p.2
      have h1 := hterm_bd p.1 p.2
      change ‖f ⟨p.1, p.2⟩ * (z ^ p.1 * w ^ p.2)‖ ≤ B * ((‖z‖ / ‖z₁‖) ^ p.1 * (‖w‖ / ‖w₁‖) ^ p.2)
      rw [norm_mul, norm_mul, norm_pow, norm_pow, div_pow, div_pow]
      have h2 : ‖f ⟨p.1, p.2⟩‖ * (‖z‖ ^ p.1 * ‖w‖ ^ p.2) * (‖z₁‖ ^ p.1 * ‖w₁‖ ^ p.2) =
          (‖f ⟨p.1, p.2⟩‖ * ‖z₁‖ ^ p.1 * ‖w₁‖ ^ p.2) * (‖z‖ ^ p.1 * ‖w‖ ^ p.2) := by ring
      have h3 : (‖f ⟨p.1, p.2⟩‖ * ‖z₁‖ ^ p.1 * ‖w₁‖ ^ p.2) * (‖z‖ ^ p.1 * ‖w‖ ^ p.2) ≤
          B * (‖z‖ ^ p.1 * ‖w‖ ^ p.2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h4 : B * (‖z‖ ^ p.1 / ‖z₁‖ ^ p.1 * (‖w‖ ^ p.2 / ‖w₁‖ ^ p.2)) *
          (‖z₁‖ ^ p.1 * ‖w₁‖ ^ p.2) = B * (‖z‖ ^ p.1 * ‖w‖ ^ p.2) := by
        field_simp [hz1p.ne', hw1p.ne']
      nlinarith [mul_pos hz1p hw1p]
    have hinner_zero : ∀ w ∈ Metric.ball w₀ r', ∀ a : ℕ,
        (∑' b : ℕ, f ⟨a, b⟩ * w ^ b) = 0 := by
      intro w hw_mem
      have hw_dist : ‖w - w₀‖ < r' := by simpa [Metric.mem_ball, dist_eq_norm] using hw_mem
      have hw_lt : ‖w‖ < ‖w₁‖ := by
        have h1 : ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (w - w₀) w₀
        have h2 : r' ≤ ‖w₁‖ - ‖w₀‖ := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith
      let c : ℕ → ℂ := fun a => ∑' b : ℕ, f ⟨a, b⟩ * w ^ b
      have hq_w : 0 ≤ ‖w‖ / ‖w₁‖ := div_nonneg (norm_nonneg w) hw₁_pos.le
      have hq_w1 : ‖w‖ / ‖w₁‖ < 1 := (div_lt_one hw₁_pos).2 hw_lt
      have hbd_c : ∀ a : ℕ, ‖c a‖ * ‖z₁‖ ^ a ≤ B * (1 - ‖w‖ / ‖w₁‖)⁻¹ := by
        intro a
        have hsum_a := hsum_inner w hw_lt a
        have hle1 : ‖c a‖ ≤ ∑' b : ℕ, ‖f ⟨a, b⟩ * w ^ b‖ := norm_tsum_le_tsum_norm hsum_a
        have hgeom : Summable (fun b : ℕ => (B / ‖z₁‖ ^ a) * (‖w‖ / ‖w₁‖) ^ b) :=
          (summable_geometric_of_lt_one hq_w hq_w1).mul_left _
        have hle2 : (∑' b : ℕ, ‖f ⟨a, b⟩ * w ^ b‖) ≤
            ∑' b : ℕ, (B / ‖z₁‖ ^ a) * (‖w‖ / ‖w₁‖) ^ b := by
          refine Summable.tsum_le_tsum (fun b => ?_) hsum_a hgeom
          have hz1a : 0 < ‖z₁‖ ^ a := pow_pos hz₁_pos a
          have hw1b : 0 < ‖w₁‖ ^ b := pow_pos hw₁_pos b
          have h1 := hterm_bd a b
          rw [norm_mul, norm_pow, div_pow]
          have h2 : ‖f ⟨a, b⟩‖ * ‖w‖ ^ b * (‖z₁‖ ^ a * ‖w₁‖ ^ b) =
              (‖f ⟨a, b⟩‖ * ‖z₁‖ ^ a * ‖w₁‖ ^ b) * ‖w‖ ^ b := by ring
          have h3 : (‖f ⟨a, b⟩‖ * ‖z₁‖ ^ a * ‖w₁‖ ^ b) * ‖w‖ ^ b ≤ B * ‖w‖ ^ b :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          have h4 : (B / ‖z₁‖ ^ a) * (‖w‖ ^ b / ‖w₁‖ ^ b) * (‖z₁‖ ^ a * ‖w₁‖ ^ b) =
              B * ‖w‖ ^ b := by
            field_simp [hz1a.ne', hw1b.ne']
          nlinarith [mul_pos hz1a hw1b]
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq_w hq_w1] at hle2
        have hle3 := le_trans hle1 hle2
        have hz1a : 0 < ‖z₁‖ ^ a := pow_pos hz₁_pos a
        have h4 := mul_le_mul_of_nonneg_right hle3 hz1a.le
        have h5 : B / ‖z₁‖ ^ a * (1 - ‖w‖ / ‖w₁‖)⁻¹ * ‖z₁‖ ^ a = B * (1 - ‖w‖ / ‖w₁‖)⁻¹ := by
          field_simp [hz1a.ne']
        linarith
      refine power_series_eq_zero_of_ball hz₁_pos hr' hz₁_lt hbd_c (fun z hz_mem => ?_)
      have hz_dist : ‖z - z₀‖ < r' := by simpa [Metric.mem_ball, dist_eq_norm] using hz_mem
      have hz_lt : ‖z‖ < ‖z₁‖ := by
        have h1 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (z - z₀) z₀
        have h2 : r' ≤ ‖z₁‖ - ‖z₀‖ := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
      have hzw_U : mkPhi z w ∈ U := by
        have hz_r : ‖z - z₀‖ < r := lt_of_lt_of_le hz_dist (min_le_left _ _)
        have hw_r : ‖w - w₀‖ < r := lt_of_lt_of_le hw_dist (min_le_left _ _)
        have hmem : (z, w) ∈ Metric.ball (z₀, w₀) r := by
          rw [Metric.mem_ball, Prod.dist_eq]
          exact max_lt (by simpa [dist_eq_norm] using hz_r) (by simpa [dist_eq_norm] using hw_r)
        exact hball hmem
      have hsum_zw := hsum_pair z w hz_lt hw_lt
      have hser_sum := seriesTo_of_summable hsum_zw
      have hser_zero := hUzero (mkPhi z w) hzw_U
      have htsum_zero : (∑' m : PairM, f m * phiZW z w m) = 0 :=
        tendsto_nhds_unique hser_sum hser_zero
      let e : PairM ≃ ℕ × ℕ :=
        { toFun := fun m => (m.a, m.b)
          invFun := fun p => ⟨p.1, p.2⟩
          left_inv := fun m => by cases m; rfl
          right_inv := fun p => by cases p; rfl }
      have hsum_prod : Summable (fun p : ℕ × ℕ => f ⟨p.1, p.2⟩ * (z ^ p.1 * w ^ p.2)) :=
        (Equiv.summable_iff e.symm).2 hsum_zw
      have heq1 : (∑' m : PairM, f m * phiZW z w m) =
          ∑' p : ℕ × ℕ, f ⟨p.1, p.2⟩ * (z ^ p.1 * w ^ p.2) :=
        (Equiv.tsum_eq e.symm (fun m => f m * phiZW z w m)).symm
      rw [heq1, Summable.tsum_prod hsum_prod] at htsum_zero
      rw [← htsum_zero]
      congr 1
      ext a
      dsimp [c]
      rw [← tsum_mul_right]
      congr 1
      ext b
      ring
    funext m
    obtain ⟨a, b⟩ := m
    have hbd_a : ∀ b' : ℕ, ‖f ⟨a, b'⟩‖ * ‖w₁‖ ^ b' ≤ B / ‖z₁‖ ^ a := by
      intro b'
      have hz1a : 0 < ‖z₁‖ ^ a := pow_pos hz₁_pos a
      have h1 := hterm_bd a b'
      rw [le_div_iff₀ hz1a]
      linarith
    exact power_series_eq_zero_of_ball hw₁_pos hr' hw₁_lt hbd_a
      (fun w hw => hinner_zero w hw a) b

private def fBad (m : PairM) : ℂ :=
  if m.b = 0 then (m.a.factorial : ℂ) else 0

private lemma seriesTo_fBad_zero (w : ℂ) : SeriesTo fBad (phiZW 0 w) 1 := by
  rw [seriesTo_iff]
  have hconst : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), fBad (pairEquiv.symm k) * phiZW 0 w (pairEquiv.symm k)) = 1 := by
    intro n
    rw [Finset.sum_eq_single 0]
    · have h0 : pairEquiv.symm 0 = ⟨0, 0⟩ := by simp [pairEquiv]
      simp [h0, fBad, phiZW]
    · intro k _ hk0
      have hne : pairEquiv.symm k ≠ ⟨0, 0⟩ := by
        intro h
        have h1 := congrArg pairEquiv h
        simp [pairEquiv] at h1
        exact hk0 h1
      rcases hm : pairEquiv.symm k with ⟨a, b⟩
      by_cases hb : b = 0
      · have ha : a ≠ 0 := by
          intro ha0
          apply hne
          rw [hm, ha0, hb]
        simp [fBad, phiZW, hb, zero_pow ha]
      · simp [fBad, hb]
    · intro h0
      exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h0
  exact tendsto_const_nhds.congr (fun n => (hconst n).symm)

private lemma not_seriesTo_fBad_ne_zero {z w s : ℂ} (hz : z ≠ 0) :
    ¬ SeriesTo fBad (phiZW z w) s := by
  intro hser
  obtain ⟨B, hB0, hB⟩ := exists_bound_of_seriesTo hser
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hbound_a : ∀ a : ℕ, (1 : ℝ) ≤ B * (‖z‖⁻¹ ^ a / (a.factorial : ℝ)) := by
    intro a
    have h1 := hB ⟨a, 0⟩
    simp only [fBad, ite_true, phiZW, MonoidHom.coe_mk, OneHom.coe_mk, pow_zero, mul_one,
      norm_mul, Complex.norm_natCast, norm_pow] at h1
    have hfac : (0 : ℝ) < (a.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos a)
    have hpow : (0 : ℝ) < ‖z‖ ^ a := pow_pos hzpos a
    have h2 : (1 : ℝ) * ((a.factorial : ℝ) * ‖z‖ ^ a) ≤ B := by linarith
    have h3 : (1 : ℝ) ≤ B / ((a.factorial : ℝ) * ‖z‖ ^ a) := (le_div_iff₀ (mul_pos hfac hpow)).2 h2
    have h4 : B / ((a.factorial : ℝ) * ‖z‖ ^ a) = B * (‖z‖⁻¹ ^ a / (a.factorial : ℝ)) := by
      rw [inv_pow]
      field_simp [hfac.ne', hpow.ne']
    linarith
  have htend : Tendsto (fun a : ℕ => B * (‖z‖⁻¹ ^ a / (a.factorial : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.summable_pow_div_factorial ‖z‖⁻¹).tendsto_atTop_zero.const_mul B
  have hle : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hbound_a)
  linarith

private lemma interior_convSet_fBad : @interior _ (ptTop Phi) (convSet Phi fBad) = ∅ := by
  ext φ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hmem
  rw [@mem_interior _ (ptTop Phi)] at hmem
  obtain ⟨U, hUsub, hUopen, hφU⟩ := hmem
  obtain ⟨z, w, hφeq⟩ := φ.2
  have hpre_open : IsOpen ((fun p : ℂ × ℂ => mkPhi p.1 p.2) ⁻¹' U) :=
    @Continuous.isOpen_preimage _ _ inferInstance (ptTop Phi) _ continuous_mkPhi U hUopen
  have hmem0 : (z, w) ∈ (fun p : ℂ × ℂ => mkPhi p.1 p.2) ⁻¹' U := by
    have hmk : mkPhi z w = φ := Subtype.ext hφeq.symm
    simpa [Set.mem_preimage, hmk] using hφU
  rw [Metric.isOpen_iff] at hpre_open
  obtain ⟨r, hr, hball⟩ := hpre_open (z, w) hmem0
  obtain ⟨z₁, hz₁_ball, hz₁_lt⟩ := exists_larger_in_ball z hr
  have hz₁_ne : z₁ ≠ 0 := by
    intro h0
    have := lt_of_le_of_lt (norm_nonneg z) hz₁_lt
    simp [h0] at this
  have hzw₁_U : mkPhi z₁ w ∈ U := by
    have hmem : (z₁, w) ∈ Metric.ball (z, w) r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (by simpa [dist_eq_norm] using hz₁_ball) (by simpa using hr)
    exact hball hmem
  obtain ⟨s, hs⟩ := hUsub hzw₁_U
  exact not_seriesTo_fBad_ne_zero hz₁_ne hs

private lemma w_disproof : ¬ (∀ (M : Type) [CommMonoid M] [LinearOrder M] [Infinite M]
    (Φ : Set (M →* ℂ)), IsGFS Φ → ∀ f : M → ℂ, @interior _ (ptTop Φ) (convSet Φ f) = ∅ →
      convSet Φ f = ∅ ∨
        ∃ φ₀ : ↥Φ, (∀ m : M, m ≠ 1 → (φ₀ : M →* ℂ) m = 0) ∧ convSet Φ f = {φ₀}) := by
  intro hmain
  have hres := hmain PairM Phi isGFS_Phi fBad interior_convSet_fBad
  have hmem0 : mkPhi 0 0 ∈ convSet Phi fBad := ⟨1, seriesTo_fBad_zero 0⟩
  have hmem1 : mkPhi 0 1 ∈ convSet Phi fBad := ⟨1, seriesTo_fBad_zero 1⟩
  rcases hres with hempty | ⟨φ₀, _, hsing⟩
  · rw [hempty] at hmem0
    exact hmem0
  · rw [hsing] at hmem0 hmem1
    have heq : mkPhi 0 0 = mkPhi 0 1 := hmem0.trans hmem1.symm
    have hval := congrArg (fun ψ : ↥Phi => (ψ : PairM →* ℂ) ⟨0, 1⟩) heq
    simp [mkPhi, phiZW] at hval

end OMA.S_mo_466095

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466095.main) := OMA.S_mo_466095.w_disproof
