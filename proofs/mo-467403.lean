import OMAStatements.S_mo_467403
import Mathlib

open OMA.S_mo_467403 Set Filter
open scoped Topology

private lemma eval_nil (t : ℝ) : eval [] t = 0 := by simp [eval]

private lemma eval_cons (p : ℝ × ℝ) (L : ExpSum) (t : ℝ) :
    eval (p :: L) t = p.1 * Real.exp (p.2 * t) + eval L t := by
  simp [eval]

private lemma eval_append (L R : ExpSum) (t : ℝ) :
    eval (L ++ R) t = eval L t + eval R t := by
  simp [eval]

private lemma eval_scale (c : ℝ) (L : ExpSum) (t : ℝ) :
    eval (scale c L) t = c * eval L t := by
  induction L with
  | nil => simp [scale, eval]
  | cons p L ih =>
    simp only [scale, List.map_cons, eval_cons] at ih ⊢
    rw [ih]
    ring

private lemma eval_mul (L R : ExpSum) (t : ℝ) :
    eval (mul L R) t = eval L t * eval R t := by
  induction L with
  | nil => simp [mul, eval]
  | cons p L ih =>
    have hrow : ∀ S : ExpSum,
        eval (S.map fun q => (p.1 * q.1, p.2 + q.2)) t =
          (p.1 * Real.exp (p.2 * t)) * eval S t := by
      intro S
      induction S with
      | nil => simp [eval]
      | cons q S ihS =>
        simp only [List.map_cons, eval_cons] at ihS ⊢
        rw [ihS, add_mul, Real.exp_add]
        ring
    simp only [mul, List.flatMap_cons, eval_append, eval_cons] at ih ⊢
    rw [hrow R, ih]
    ring

private lemma eval_powers (L : ExpSum) (k : ℕ) (t : ℝ) :
    eval (powers L k) t = (eval L t) ^ k := by
  induction k with
  | zero => simp [powers, eval]
  | succ k ih =>
    simp only [powers, eval_mul, ih, pow_succ]

private lemma eval_continuous (L : ExpSum) : Continuous (eval L) := by
  induction L with
  | nil =>
    have : eval [] = fun _ => (0 : ℝ) := funext eval_nil
    rw [this]
    exact continuous_const
  | cons p L ih =>
    have : eval (p :: L) = fun t => p.1 * Real.exp (p.2 * t) + eval L t := funext (eval_cons p L)
    rw [this]
    fun_prop

private lemma integralTerm_eq (a b : ℝ) (p : ℝ × ℝ) :
    integralTerm a b p = ∫ t in a..b, p.1 * Real.exp (p.2 * t) := by
  unfold integralTerm
  by_cases hp : p.2 = 0
  · simp [hp]
    ring
  · simp only [hp, ↓reduceIte]
    have hderiv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun x => p.1 * Real.exp (p.2 * x) / p.2) (p.1 * Real.exp (p.2 * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x => p.2 * x) p.2 t := by
        simpa using (hasDerivAt_id t).const_mul p.2
      have h2 : HasDerivAt (fun x => Real.exp (p.2 * x)) (Real.exp (p.2 * t) * p.2) t :=
        (Real.hasDerivAt_exp (p.2 * t)).comp t h1
      have h3 := (h2.const_mul p.1).div_const p.2
      have h3' : p.1 * (Real.exp (p.2 * t) * p.2) / p.2 = p.1 * Real.exp (p.2 * t) := by
        field_simp [hp]
      rwa [h3'] at h3
    have hint : IntervalIntegrable (fun t => p.1 * Real.exp (p.2 * t)) MeasureTheory.volume a b :=
      (by fun_prop : Continuous fun t => p.1 * Real.exp (p.2 * t)).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring

private lemma sum_integralTerm_eq (a b : ℝ) (L : ExpSum) :
    (L.map (integralTerm a b)).sum = ∫ t in a..b, eval L t := by
  induction L with
  | nil => simp [eval]
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, ih, integralTerm_eq]
    have h1 : IntervalIntegrable (fun t => p.1 * Real.exp (p.2 * t)) MeasureTheory.volume a b :=
      (by fun_prop : Continuous fun t => p.1 * Real.exp (p.2 * t)).intervalIntegrable a b
    have h2 : IntervalIntegrable (eval L) MeasureTheory.volume a b :=
      (eval_continuous L).intervalIntegrable a b
    rw [← intervalIntegral.integral_add h1 h2]
    rfl

private lemma terms_eq_integral (A B : ExpSum) (M a b : ℝ) (k : ℕ) :
    terms A B M a b k =
      ∫ t in a..b, (M⁻¹ * (eval A t * eval B t)) * (1 - M⁻¹ * (eval B t) ^ 2) ^ k := by
  unfold terms
  rw [sum_integralTerm_eq]
  congr 1
  funext t
  rw [eval_mul, eval_scale, eval_mul, eval_powers, eval_cons, eval_scale, eval_mul]
  simp only [zero_mul, Real.exp_zero, one_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_467403.main := by
  intro A B a b hab hBne
  have hIcc_ne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  have hIcc_cpt : IsCompact (Icc a b) := isCompact_Icc
  have hBsq_cont : Continuous (fun t => (eval B t) ^ 2) := (eval_continuous B).pow 2
  obtain ⟨tmin, htmin_mem, htmin⟩ := hIcc_cpt.exists_isMinOn hIcc_ne hBsq_cont.continuousOn
  obtain ⟨tmax, htmax_mem, htmax⟩ := hIcc_cpt.exists_isMaxOn hIcc_ne hBsq_cont.continuousOn
  have hAB_cont : Continuous (fun t => |eval A t * eval B t|) :=
    ((eval_continuous A).mul (eval_continuous B)).abs
  obtain ⟨t1, ht1_mem, ht1⟩ := hIcc_cpt.exists_isMaxOn hIcc_ne hAB_cont.continuousOn
  have hdiv_cont : ContinuousOn (fun t => |eval A t / eval B t|) (Icc a b) :=
    ((eval_continuous A).continuousOn.div (eval_continuous B).continuousOn hBne).abs
  obtain ⟨t2, ht2_mem, ht2⟩ := hIcc_cpt.exists_isMaxOn hIcc_ne hdiv_cont
  set m : ℝ := (eval B tmin) ^ 2
  set Bmax : ℝ := (eval B tmax) ^ 2
  set C1 : ℝ := |eval A t1 * eval B t1|
  set C2 : ℝ := |eval A t2 / eval B t2|
  have hm_pos : 0 < m := sq_pos_of_ne_zero (hBne tmin htmin_mem)
  have hBmax_nn : 0 ≤ Bmax := sq_nonneg _
  have hC1_nn : 0 ≤ C1 := abs_nonneg _
  have hC2_nn : 0 ≤ C2 := abs_nonneg _
  set M : ℝ := Bmax + 1
  have hM_pos : 0 < M := by linarith
  set r : ℝ := 1 - m / M
  have hm_le_Bmax : m ≤ Bmax := htmax htmin_mem
  have hr0 : 0 ≤ r := by
    have : m / M ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
    linarith
  have hr1 : r < 1 := by
    have : 0 < m / M := div_pos hm_pos hM_pos
    linarith
  have hq_bounds : ∀ t ∈ Icc a b,
      0 ≤ 1 - M⁻¹ * (eval B t) ^ 2 ∧ 1 - M⁻¹ * (eval B t) ^ 2 ≤ r := by
    intro t ht
    have hlo : m ≤ (eval B t) ^ 2 := htmin ht
    have hhi : (eval B t) ^ 2 ≤ Bmax := htmax ht
    constructor
    · have : M⁻¹ * (eval B t) ^ 2 ≤ 1 := by
        rw [inv_mul_eq_div, div_le_one hM_pos]
        linarith
      linarith
    · have : m / M ≤ M⁻¹ * (eval B t) ^ 2 := by
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hlo hM_pos.le
      linarith
  have hterm_bound : ∀ k : ℕ, ‖terms A B M a b k‖ ≤ (M⁻¹ * C1 * (b - a)) * r ^ k := by
    intro k
    rw [terms_eq_integral]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t =>
        (M⁻¹ * (eval A t * eval B t)) * (1 - M⁻¹ * (eval B t) ^ 2) ^ k)
      (a := a) (b := b) (C := M⁻¹ * C1 * r ^ k) (fun t ht => by
        rw [Set.uIoc_of_le hab] at ht
        have htIcc : t ∈ Icc a b := Ioc_subset_Icc_self ht
        have hqb := hq_bounds t htIcc
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hM_pos),
            abs_of_nonneg hqb.1]
        have h1 : |eval A t * eval B t| ≤ C1 := ht1 htIcc
        have h2 : (1 - M⁻¹ * (eval B t) ^ 2) ^ k ≤ r ^ k := pow_le_pow_left₀ hqb.1 hqb.2 k
        have h3 : M⁻¹ * |eval A t * eval B t| ≤ M⁻¹ * C1 :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM_pos.le)
        exact mul_le_mul h3 h2 (pow_nonneg hqb.1 k) (mul_nonneg (inv_nonneg.mpr hM_pos.le) hC1_nn))
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hle
    linarith
  have hsummable : Summable (terms A B M a b) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bound ?_
    exact (summable_geometric_of_lt_one hr0 hr1).mul_left (M⁻¹ * C1 * (b - a))
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, terms A B M a b k)
      atTop (𝓝 (∫ t in a..b, eval A t / eval B t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hgeom : Tendsto (fun N : ℕ => (C2 * (b - a)) * r ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (C2 * (b - a))
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hgeom) ε hε
    refine ⟨N0, fun N hN => ?_⟩
    have hdiff : (∑ k ∈ Finset.range N, terms A B M a b k) - ∫ t in a..b, eval A t / eval B t =
        ∫ t in a..b, -((eval A t / eval B t) * (1 - M⁻¹ * (eval B t) ^ 2) ^ N) := by
      have hcont_k : ∀ k : ℕ, Continuous fun t =>
          (M⁻¹ * (eval A t * eval B t)) * (1 - M⁻¹ * (eval B t) ^ 2) ^ k := fun k =>
        (continuous_const.mul ((eval_continuous A).mul (eval_continuous B))).mul
          ((continuous_const.sub (continuous_const.mul ((eval_continuous B).pow 2))).pow k)
      have hsum_int : ∑ k ∈ Finset.range N, terms A B M a b k =
          ∫ t in a..b, ∑ k ∈ Finset.range N,
            (M⁻¹ * (eval A t * eval B t)) * (1 - M⁻¹ * (eval B t) ^ 2) ^ k := by
        simp_rw [terms_eq_integral]
        rw [← intervalIntegral.integral_finsetSum]
        intro k _
        exact (hcont_k k).intervalIntegrable a b
      rw [hsum_int]
      have hint1 : IntervalIntegrable (fun t => ∑ k ∈ Finset.range N,
          (M⁻¹ * (eval A t * eval B t)) * (1 - M⁻¹ * (eval B t) ^ 2) ^ k) MeasureTheory.volume a b :=
        (continuous_finsetSum _ fun k _ => hcont_k k).intervalIntegrable a b
      have hint2 : IntervalIntegrable (fun t => eval A t / eval B t) MeasureTheory.volume a b := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hab]
        exact (eval_continuous A).continuousOn.div (eval_continuous B).continuousOn hBne
      rw [← intervalIntegral.integral_sub hint1 hint2]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have hBt : eval B t ≠ 0 := hBne t ht
      have hMne : M ≠ 0 := hM_pos.ne'
      have hqne : 1 - M⁻¹ * (eval B t) ^ 2 ≠ 1 := by
        intro h
        have h0 : M⁻¹ * (eval B t) ^ 2 = 0 := by linarith
        rcases mul_eq_zero.mp h0 with h1 | h2
        · exact hMne (inv_eq_zero.mp h1)
        · exact hBt (sq_eq_zero_iff.mp h2)
      dsimp only
      rw [← Finset.mul_sum, geom_sum_eq hqne]
      field_simp [hBt, hMne]
      ring
    rw [Real.dist_eq, hdiff]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t =>
        -((eval A t / eval B t) * (1 - M⁻¹ * (eval B t) ^ 2) ^ N))
      (a := a) (b := b) (C := C2 * r ^ N) (fun t ht => by
        rw [Set.uIoc_of_le hab] at ht
        have htIcc : t ∈ Icc a b := Ioc_subset_Icc_self ht
        have hqb := hq_bounds t htIcc
        rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_pow, abs_of_nonneg hqb.1]
        exact mul_le_mul (ht2 htIcc) (pow_le_pow_left₀ hqb.1 hqb.2 N) (pow_nonneg hqb.1 N) hC2_nn)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm
    have hε' := hN0 N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg hC2_nn (sub_nonneg.mpr hab)) (pow_nonneg hr0 N))] at hε'
    linarith
  refine ⟨M, hM_pos, ?_⟩
  have heq : ∑' k, terms A B M a b k = ∫ t in a..b, eval A t / eval B t :=
    tendsto_nhds_unique hsummable.hasSum.tendsto_sum_nat htend
  rw [← heq]
  exact hsummable.hasSum
