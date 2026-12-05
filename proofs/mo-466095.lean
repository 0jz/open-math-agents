import OMAStatements.S_mo_466095
import Mathlib

open Filter Topology

namespace MO466095

open OMA.S_mo_466095

/-- The homomorphism `n ↦ z ^ n` on the free monoid on one generator. -/
noncomputable def psi (z : ℂ) : Multiplicative ℕ →* ℂ where
  toFun m := z ^ (Multiplicative.toAdd m)
  map_one' := by simp
  map_mul' a b := by simp [pow_add]

lemma psi_apply (z : ℂ) (m : Multiplicative ℕ) : psi z m = z ^ (Multiplicative.toAdd m) := rfl

lemma hom_eq_psi (φ : Multiplicative ℕ →* ℂ) : psi (φ (Multiplicative.ofAdd 1)) = φ := by
  ext
  simp [psi_apply]

/-- The homomorphisms `n ↦ z ^ n` with `1 ≤ ‖z‖`. -/
def Phi : Set (Multiplicative ℕ →* ℂ) := {φ | 1 ≤ ‖φ (Multiplicative.ofAdd 1)‖}

lemma psi_mem (z : ℂ) (hz : 1 ≤ ‖z‖) : psi z ∈ Phi := by
  show 1 ≤ ‖psi z (Multiplicative.ofAdd 1)‖
  simpa [psi_apply] using hz

lemma psum_psi (f : Multiplicative ℕ → ℂ) (z : ℂ) (n : ℕ) :
    psum f (psi z) (Multiplicative.ofAdd n) =
      ∑ k ∈ Finset.range (n + 1), f (Multiplicative.ofAdd k) * z ^ k := by
  unfold psum
  have hs : Set.Iic (Multiplicative.ofAdd n) =
      ↑((Finset.range (n + 1)).map
        ⟨Multiplicative.ofAdd, Multiplicative.ofAdd.injective⟩) := by
    ext m
    simp only [Set.mem_Iic, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
      Finset.coe_range, Set.mem_Iio]
    constructor
    · intro h
      exact ⟨Multiplicative.toAdd m, Nat.lt_succ_of_le h, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact Nat.le_of_lt_succ hk
  rw [hs, finsum_mem_coe_finset, Finset.sum_map]
  rfl

lemma seriesTo_iff (f : Multiplicative ℕ → ℂ) (z s : ℂ) :
    SeriesTo f (psi z) s ↔
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), f (Multiplicative.ofAdd k) * z ^ k)
        atTop (𝓝 s) := by
  unfold SeriesTo
  have h : psum f (psi z) = fun m : Multiplicative ℕ =>
      ∑ k ∈ Finset.range (Multiplicative.toAdd m + 1), f (Multiplicative.ofAdd k) * z ^ k :=
    funext fun m => psum_psi f z (Multiplicative.toAdd m)
  rw [h]
  exact Iff.rfl

lemma open_pre (U : Set ↥Phi) (hU : @IsOpen _ (ptTop Phi) U) :
    ∃ V : Set ℂ, IsOpen V ∧
      ∀ (z : ℂ) (hz : psi z ∈ Phi), ((⟨psi z, hz⟩ : ↥Phi) ∈ U ↔ z ∈ V) := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  have hc : Continuous (fun z : ℂ => fun m : Multiplicative ℕ => z ^ (Multiplicative.toAdd m)) :=
    continuous_pi fun m => continuous_pow _
  exact ⟨_, hV.preimage hc, fun z hz => Iff.rfl⟩

lemma exists_larger (V : Set ℂ) (hV : IsOpen V) (z0 : ℂ) (h0 : z0 ∈ V) (hz0 : z0 ≠ 0) :
    ∃ z1 ∈ V, ‖z0‖ < ‖z1‖ := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV z0 h0
  have hn : 0 < ‖z0‖ := norm_pos_iff.2 hz0
  have ht : 0 < ε / (2 * ‖z0‖) := by positivity
  refine ⟨z0 + ((ε / (2 * ‖z0‖) : ℝ) : ℂ) * z0, hb ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    have : ε / (2 * ‖z0‖) * ‖z0‖ = ε / 2 := by field_simp
    linarith
  · have h1 : z0 + ((ε / (2 * ‖z0‖) : ℝ) : ℂ) * z0 = ((1 + ε / (2 * ‖z0‖) : ℝ) : ℂ) * z0 := by
      push_cast; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith [mul_pos ht hn]

lemma terms_tendsto_zero (a : ℕ → ℂ) (z s : ℂ)
    (h : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), a k * z ^ k) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ => a n * z ^ n) atTop (𝓝 0) := by
  have h1 := (h.comp (tendsto_add_atTop_nat 1)).sub h
  rw [sub_self] at h1
  rw [← tendsto_add_atTop_iff_nat 1]
  refine h1.congr fun n => ?_
  simp [Finset.sum_range_succ]

lemma coeff_zero (a : ℕ → ℂ) (W : Set ℂ) (hW : IsOpen W) (z1 : ℂ) (hz1 : z1 ∈ W) (hz1' : z1 ≠ 0)
    (h : ∀ z ∈ W, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), a k * z ^ k) atTop (𝓝 0)) :
    a = 0 := by
  obtain ⟨z2, hz2W, hlt⟩ := exists_larger W hW z1 hz1 hz1'
  have hz2pos : 0 < ‖z2‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  have hterm : Tendsto (fun n : ℕ => a n * z2 ^ n) atTop (𝓝 0) :=
    terms_tendsto_zero a z2 0 (h z2 hz2W)
  have hrad : ((‖z2‖₊ : NNReal) : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    apply (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_tendsto (l := 0)
    refine (tendsto_zero_iff_norm_tendsto_zero.1 hterm).congr fun n => ?_
    rw [norm_mul, norm_pow, FormalMultilinearSeries.ofScalars_norm, coe_nnnorm]
  have hpos : 0 < (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine lt_of_lt_of_le ?_ hrad
    simpa using hz2pos
  have hF := (FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall hpos
  have hsub : Metric.ball (0 : ℂ) ‖z2‖ ⊆
      Metric.eball (0 : ℂ) (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    intro z hz
    rw [Metric.mem_eball]
    refine lt_of_lt_of_le ?_ hrad
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [edist_zero_right, enorm_lt_coe]
    exact hz
  have hF0 : ∀ z ∈ W, ‖z‖ < ‖z2‖ → (FormalMultilinearSeries.ofScalars ℂ a).sum z = 0 := by
    intro z hzW hz
    have hs := hF.hasSum (hsub (show z ∈ Metric.ball (0 : ℂ) ‖z2‖ by simpa using hz))
    rw [zero_add] at hs
    have ht := hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine tendsto_nhds_unique ht ?_
    refine (h z hzW).congr fun n => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have han : AnalyticOnNhd ℂ (FormalMultilinearSeries.ofScalars ℂ a).sum
      (Metric.ball (0 : ℂ) ‖z2‖) := hF.analyticOnNhd.mono hsub
  have hpre : IsPreconnected (Metric.ball (0 : ℂ) ‖z2‖) := (convex_ball _ _).isPreconnected
  have hz1ball : z1 ∈ Metric.ball (0 : ℂ) ‖z2‖ := by simpa using hlt
  have hev : (FormalMultilinearSeries.ofScalars ℂ a).sum =ᶠ[𝓝 z1] 0 := by
    have hm : W ∩ Metric.ball (0 : ℂ) ‖z2‖ ∈ 𝓝 z1 :=
      (hW.inter Metric.isOpen_ball).mem_nhds ⟨hz1, hz1ball⟩
    filter_upwards [hm] with z hz
    exact hF0 z hz.1 (by simpa using hz.2)
  have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hz1ball hev
  have hev0 : ∀ᶠ z in 𝓝 (0 : ℂ), (FormalMultilinearSeries.ofScalars ℂ a).sum z = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hz2pos] with z hz using heq hz
  have hp0 := hF.hasFPowerSeriesAt.locally_zero_iff.1 hev0
  exact (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).1 hp0

/-- The coefficients `1 / ((n + 1) (n + 2))`, written as a telescoping difference. -/
noncomputable def a0 : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + 2)

lemma diverge (z : ℂ) (hz : 1 < ‖z‖) (s : ℂ) :
    ¬ Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), a0 k * z ^ k) atTop (𝓝 s) := by
  intro h
  have h1 := tendsto_zero_iff_norm_tendsto_zero.1 (terms_tendsto_zero a0 z s h)
  have h2 := tendsto_pow_const_div_const_pow_of_one_lt 2 hz
  have h3 := h1.mul h2
  rw [mul_zero] at h3
  have h4 := (tendsto_order.1 h3).2 (1 / 6) (by norm_num)
  obtain ⟨n, hn, hn1⟩ := (h4.and (eventually_ge_atTop 1)).exists
  have hzn : 0 < ‖z‖ ^ n := by positivity
  have ha : ‖a0 n‖ = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    have e1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
    have e2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
    have : a0 n = ((1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) : ℝ) : ℂ) := by
      unfold a0
      push_cast
      field_simp
      ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, norm_pow, ha] at hn
  have e : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) * ‖z‖ ^ n * ((n : ℝ) ^ 2 / ‖z‖ ^ n) =
      (n : ℝ) ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    field_simp
  rw [e] at hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [div_lt_iff₀ (by positivity)] at hn
  nlinarith

lemma conv_one :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), a0 k * (1 : ℂ) ^ k) atTop (𝓝 1) := by
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), a0 k * (1 : ℂ) ^ k =
      1 - 1 / (((n + 1 : ℕ) : ℂ) + 1) := by
    intro n
    induction n with
    | zero => simp [a0]; norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [a0, one_pow, mul_one]
      push_cast
      ring
  have h1 : Tendsto (fun n : ℕ => (1 : ℂ) - 1 / (((n + 1 : ℕ) : ℂ) + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_atTop_nat 1))
  rw [sub_zero] at h1
  exact h1.congr fun n => (hsum n).symm

/-- The counterexample coefficient function. -/
noncomputable def f0 : Multiplicative ℕ → ℂ := fun m => a0 (Multiplicative.toAdd m)

lemma isGFS : IsGFS Phi := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (wellFounded_lt : WellFounded (fun a b : ℕ => a < b))
  · intro a b
    exact Set.finite_Icc (α := ℕ) a b
  · exact ⟨psi 1, psi_mem 1 (by simp)⟩
  · intro f U hU hne h0
    obtain ⟨φ, hφ⟩ := hne
    obtain ⟨V, hV, hVU⟩ := open_pre U hU
    have hz0 : 1 ≤ ‖(φ : Multiplicative ℕ →* ℂ) (Multiplicative.ofAdd 1)‖ := φ.2
    have hz0V : (φ : Multiplicative ℕ →* ℂ) (Multiplicative.ofAdd 1) ∈ V := by
      refine (hVU _ (psi_mem _ hz0)).1 ?_
      have : (⟨psi ((φ : Multiplicative ℕ →* ℂ) (Multiplicative.ofAdd 1)), psi_mem _ hz0⟩ : ↥Phi)
          = φ := Subtype.ext (hom_eq_psi _)
      rw [this]
      exact hφ
    obtain ⟨z1, hz1V, hlt⟩ := exists_larger V hV _ hz0V
      (norm_pos_iff.1 (lt_of_lt_of_le one_pos hz0))
    have hz1 : 1 < ‖z1‖ := lt_of_le_of_lt hz0 hlt
    have hWo : IsOpen (V ∩ {z : ℂ | 1 < ‖z‖}) :=
      hV.inter (isOpen_lt continuous_const continuous_norm)
    have ha : (fun n : ℕ => f (Multiplicative.ofAdd n)) = 0 := by
      refine coeff_zero _ (V ∩ {z : ℂ | 1 < ‖z‖}) hWo z1 ⟨hz1V, hz1⟩
        (norm_pos_iff.1 (lt_trans one_pos hz1)) ?_
      intro z hz
      have hzm : psi z ∈ Phi := psi_mem z (le_of_lt hz.2)
      exact (seriesTo_iff f z 0).1 (h0 ⟨psi z, hzm⟩ ((hVU z hzm).2 hz.1))
    funext m
    exact congrFun ha (Multiplicative.toAdd m)

lemma interior_empty : @interior _ (ptTop Phi) (convSet Phi f0) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro φ hφ
  obtain ⟨V, hV, hVU⟩ := open_pre _ (@isOpen_interior _ (ptTop Phi) (convSet Phi f0))
  have hz0 : 1 ≤ ‖(φ : Multiplicative ℕ →* ℂ) (Multiplicative.ofAdd 1)‖ := φ.2
  have hz0V : (φ : Multiplicative ℕ →* ℂ) (Multiplicative.ofAdd 1) ∈ V := by
    refine (hVU _ (psi_mem _ hz0)).1 ?_
    have : (⟨psi ((φ : Multiplicative ℕ →* ℂ) (Multiplicative.ofAdd 1)), psi_mem _ hz0⟩ : ↥Phi)
        = φ := Subtype.ext (hom_eq_psi _)
    rw [this]
    exact hφ
  obtain ⟨z1, hz1V, hlt⟩ := exists_larger V hV _ hz0V
    (norm_pos_iff.1 (lt_of_lt_of_le one_pos hz0))
  have hz1 : 1 < ‖z1‖ := lt_of_le_of_lt hz0 hlt
  have hzm : psi z1 ∈ Phi := psi_mem z1 (le_of_lt hz1)
  have hmem := @interior_subset _ (ptTop Phi) (convSet Phi f0) _ ((hVU z1 hzm).2 hz1V)
  obtain ⟨s, hs⟩ := hmem
  exact diverge z1 hz1 s ((seriesTo_iff f0 z1 s).1 hs)

end MO466095

open MO466095 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466095.main) := by
  intro h
  rcases h (Multiplicative ℕ) Phi isGFS f0 interior_empty with h1 | ⟨φ₀, h0, -⟩
  · have hm : (⟨psi 1, psi_mem 1 (by simp)⟩ : ↥Phi) ∈ OMA.S_mo_466095.convSet Phi f0 :=
      ⟨1, (seriesTo_iff f0 1 1).2 conv_one⟩
    rw [h1] at hm
    exact hm
  · have h2 : 1 ≤ ‖(φ₀ : Multiplicative ℕ →* ℂ) (Multiplicative.ofAdd 1)‖ := φ₀.2
    have h3 := h0 (Multiplicative.ofAdd 1) (by simp)
    rw [h3, norm_zero] at h2
    linarith
