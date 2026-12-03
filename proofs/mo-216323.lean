import OMAStatements.S_mo_216323
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.UnitInterval

open Complex Set Filter Asymptotics
open scoped Topology unitInterval

namespace OMA.S_mo_216323

private theorem isOpen_halfPlane (a : ℝ) : IsOpen (halfPlane a) :=
  isOpen_lt continuous_const continuous_re

private theorem primeTerm_norm (p : Nat.Primes) (s : ℂ) :
    ‖primeTerm p s‖ = (p.val : ℝ) ^ (-s.re) := by
  rw [primeTerm, norm_natCast_cpow_of_pos p.prop.pos, neg_re]

private theorem primeTerm_norm_lt_one (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    ‖primeTerm p s‖ < 1 := by
  rw [primeTerm_norm]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (neg_neg_of_pos hs)

private theorem primeTerm_differentiable (p : Nat.Primes) : Differentiable ℂ (primeTerm p) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  change Differentiable ℂ (fun s : ℂ ↦ (p : ℂ) ^ (-s))
  simp_rw [cpow_def_of_ne_zero hp]
  fun_prop

private theorem primeTerm_two (p : Nat.Primes) (s : ℂ) :
    primeTerm p (2 * s) = primeTerm p s ^ 2 := by
  unfold primeTerm
  rw [← cpow_nat_mul]
  congr 1
  push_cast
  ring

private theorem correction_differentiableAt (z : ℂ) (p : Nat.Primes) {s : ℂ}
    (hs : 0 < s.re) : DifferentiableAt ℂ (fun w ↦ correction z (primeTerm p w)) s := by
  have hx := primeTerm_norm_lt_one p hs
  have h₁ : 1 - primeTerm p s ∈ slitPlane := by
    rw [sub_eq_add_neg]
    apply mem_slitPlane_of_norm_lt_one
    simpa only [norm_neg] using hx
  have h₂ : 1 - primeTerm p s ^ 2 ∈ slitPlane := by
    rw [sub_eq_add_neg]
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx (by decide)
  have hd := (primeTerm_differentiable p).differentiableAt (x := s)
  have hlog₁ := ((differentiableAt_const (1 : ℂ)).sub hd).clog h₁
  have hlog₂ := ((differentiableAt_const (1 : ℂ)).sub (hd.pow 2)).clog h₂
  unfold correction
  fun_prop

/- The two extracted zeta factors cancel the linear and quadratic terms of the local logarithm. -/

private theorem log_quadratic (z : ℂ) :
    (fun x : ℂ ↦ log (1 + z * x) - (z * x - (z * x) ^ 2 / 2)) =O[𝓝 0]
      (fun x ↦ x ^ 3) := by
  have h : (fun x : ℂ ↦ log (1 + x) - (x - x ^ 2 / 2)) =O[𝓝 0]
      (fun x ↦ x ^ 3) := by
    convert log_sub_logTaylor_isBigO 2 using 1
    funext x
    simp [logTaylor_succ, logTaylor_zero]
    ring
  have hc : Tendsto (fun x : ℂ ↦ z * x) (𝓝 0) (𝓝 0) :=
    (continuous_const.mul continuous_id).tendsto' _ _ (mul_zero _)
  have hm := h.comp_tendsto hc
  have hmul : (fun x : ℂ ↦ (z * x) ^ 3) =O[𝓝 0] (fun x ↦ x ^ 3) := by
    simpa only [mul_pow] using
      (isBigO_refl (fun x : ℂ ↦ x ^ 3) (𝓝 0)).const_mul_left (z ^ 3)
  exact hm.trans hmul

private theorem log_square_error :
    (fun x : ℂ ↦ log (1 - x ^ 2) + x ^ 2) =O[𝓝 0] (fun x ↦ x ^ 3) := by
  have hc : Tendsto (fun x : ℂ ↦ -(x ^ 2)) (𝓝 0) (𝓝 0) :=
    ((continuous_id.pow 2).neg).tendsto' _ _ (by simp)
  have h := log_sub_self_isBigO.comp_tendsto hc
  have h' : (fun x : ℂ ↦ log (1 - x ^ 2) + x ^ 2) =O[𝓝 0] (fun x ↦ x ^ 4) := by
    convert h using 1 <;> funext x <;> simp [sub_eq_add_neg, ← pow_mul]
  exact h'.trans (isLittleO_pow_pow (show (3 : ℕ) < 4 by decide)).isBigO

private theorem correction_error (z : ℂ) :
    (fun x ↦ correction z x - 1) =O[𝓝 0] (fun x ↦ x ^ 3) := by
  let g : ℂ → ℂ := fun x ↦ log (1 + z * x) + z * log (1 - x) -
    exponentTwo z * log (1 - x ^ 2)
  have h := ((log_quadratic z).add ((log_quadratic (-1)).const_mul_left z)).sub
    (log_square_error.const_mul_left (exponentTwo z))
  have hg : g =O[𝓝 0] (fun x : ℂ ↦ x ^ 3) := by
    refine h.congr_left ?_
    intro x
    simp [g, exponentTwo, sub_eq_add_neg]
    ring
  have hg0 : Tendsto g (𝓝 0) (𝓝 0) :=
    hg.trans_tendsto ((continuous_id.pow 3).tendsto' 0 0 (by simp))
  have hExp : (fun x : ℂ ↦ exp x - 1) =O[𝓝 0] (fun x : ℂ ↦ x) := by
    simpa using exp_sub_sum_range_isBigO_pow 1
  refine ((hExp.comp_tendsto hg0).trans hg).congr' ?_ (EventuallyEq.rfl)
  have hz : Tendsto (fun x : ℂ ↦ z * x) (𝓝 0) (𝓝 0) :=
    (continuous_const.mul continuous_id).tendsto' _ _ (mul_zero _)
  have hn : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
    simpa only [Metric.mem_ball, dist_zero_right] using hw
  filter_upwards [hz.eventually hn] with x hx
  have hx' : 1 + z * x ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one hx)
  change exp (g x) - 1 = correction z x - 1
  unfold g correction
  rw [sub_eq_add_neg (log (1 + z * x) + _), add_assoc, exp_add, exp_log hx', ← sub_eq_add_neg]

private theorem summable_prime_rpow {a : ℝ} (ha : 1 < a) :
    Summable (fun p : Nat.Primes ↦ (p.val : ℝ) ^ (-a)) := by
  have h := Real.summable_nat_rpow_inv.mpr ha
  simp_rw [← Real.rpow_neg (Nat.cast_nonneg _)] at h
  exact h.comp_injective Subtype.val_injective

private theorem remainder_hasProd (z : ℂ) :
    HasProdLocallyUniformlyOn (fun p s ↦ correction z (primeTerm p s))
      (remainder z) (halfPlane (1 / 3)) := by
  apply hasProdLocallyUniformlyOn_of_forall_compact (isOpen_halfPlane _)
  intro K hK hcompact
  obtain hEmpty | hNonempty := K.eq_empty_or_nonempty
  · subst K
    rw [hasProdUniformlyOn_iff_tendstoUniformlyOn]
    exact tendstoUniformlyOn_empty
  obtain ⟨s₀, hs₀, hmin⟩ := hcompact.exists_isMinOn hNonempty continuous_re.continuousOn
  let a := s₀.re
  have ha : (1 : ℝ) / 3 < a := hK hs₀
  obtain ⟨C, hC⟩ := isBigO_iff.mp (correction_error z)
  obtain ⟨ε, hε, hbound⟩ := Metric.eventually_nhds_iff.mp hC
  let u : Nat.Primes → ℝ := fun p ↦ (p.val : ℝ) ^ (-a)
  have hu : Summable (fun p ↦ u p ^ 3) := by
    convert summable_prime_rpow (a := 3 * a) (by linarith) using 1
    funext p
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    ring
  have hu0 : ∀ᶠ p in cofinite, u p < ε := by
    filter_upwards [hu.tendsto_cofinite_zero.eventually_lt_const (pow_pos hε 3)] with p hp
    by_contra! h
    exact (not_lt_of_ge (pow_le_pow_left₀ hε.le h 3)) hp
  have hv := (hu.mul_left (max 0 C)).hasProdUniformlyOn_one_add
    (f := fun p s ↦ correction z (primeTerm p s) - 1) hcompact ?_ ?_
  · rw [hasProdUniformlyOn_iff_tendstoUniformlyOn] at hv ⊢
    change TendstoUniformlyOn _ (fun s ↦ remainder z s) atTop K
    simpa only [remainder, add_sub_cancel] using hv
  · filter_upwards [hu0] with p hp s hs
    have hx : ‖primeTerm p s‖ ≤ u p := by
      rw [primeTerm_norm]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le)
        (neg_le_neg (hmin hs))
    have hh := hbound (y := primeTerm p s) (by simpa [dist_eq_norm] using hx.trans_lt hp)
    rw [norm_pow] at hh
    exact hh.trans (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (norm_nonneg _) hx _)
      (by positivity) (le_max_left _ _))
  · exact fun p s hs ↦ ((correction_differentiableAt z p
      (lt_trans (by norm_num) (hK hs))).sub (differentiableAt_const _)).continuousAt.continuousWithinAt

private theorem remainder_analytic (z : ℂ) :
    AnalyticOnNhd ℂ (remainder z) (halfPlane (1 / 3)) :=
  ((remainder_hasProd z).differentiableOn (Eventually.of_forall fun _ ↦
    DifferentiableOn.fun_finsetProd fun p _ s hs ↦
    (correction_differentiableAt z p (lt_trans (by norm_num) hs)).differentiableWithinAt)
    (isOpen_halfPlane _)).analyticOnNhd (isOpen_halfPlane _)

/- Euler summation gives a holomorphic numerator for zeta on the positive half-plane. -/

private theorem natTerm_differentiable (n : ℕ) (hn : n ≠ 0) :
    Differentiable ℂ (fun s : ℂ ↦ (n : ℂ) ^ s) := by
  simp_rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
  fun_prop

private theorem zetaCorr_differentiable (n : ℕ) : Differentiable ℂ (zetaCorr n) := by
  unfold zetaCorr
  have h₁ := natTerm_differentiable (n + 1) (by omega)
  have h₂ := natTerm_differentiable (n + 2) (by omega)
  push_cast at h₁ h₂
  fun_prop

private theorem natTerm_norm_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖(n : ℂ) ^ (-s)‖) := by
  convert Real.summable_nat_rpow_inv.mpr hs using 1
  funext n
  rw [norm_natCast_cpow_of_re_ne_zero _ (by rw [neg_re]; linarith),
    neg_re, Real.rpow_neg (Nat.cast_nonneg n)]

private theorem zetaCorr_factor (n : ℕ) (s : ℂ) :
    zetaCorr n s = ((n + 1 : ℕ) : ℂ) ^ (1 - s) *
      (exp ((1 - s) * log (1 + 1 / ((n + 1 : ℕ) : ℂ))) -
        1 - (1 - s) / ((n + 1 : ℕ) : ℂ)) := by
  let m : ℂ := ((n + 1 : ℕ) : ℂ)
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr (by omega : n + 1 ≠ 0)
  have hmul : m * (1 + 1 / m) = (n + 2 : ℕ) := by
    rw [mul_add, mul_one, mul_one_div_cancel hm]
    dsimp [m]
    push_cast
    ring
  have hx : 1 + 1 / m ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    exact Nat.cast_ne_zero.mpr (by omega : n + 2 ≠ 0) hmul.symm
  have hpow : m ^ (1 - s) * (1 + 1 / m) ^ (1 - s) =
      ((n + 2 : ℕ) : ℂ) ^ (1 - s) := by
    rw [← hmul]
    symm
    have ha : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
    have hb : (0 : ℝ) ≤ 1 + 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    simpa [m] using mul_cpow_ofReal_nonneg ha hb (1 - s)
  rw [cpow_def_of_ne_zero hx, mul_comm (log _)] at hpow
  have hcancel : m ^ (1 - s) / m = m ^ (-s) := by
    rw [sub_eq_add_neg, cpow_add _ _ hm, cpow_one, mul_comm, mul_div_cancel_right₀ _ hm]
  change (s - 1) * m ^ (-s) + ((n + 2 : ℕ) : ℂ) ^ (1 - s) - m ^ (1 - s) = _
  rw [← hpow, ← hcancel]
  ring

private theorem zetaCorr_bound (n : ℕ) (s : ℂ) {M : ℝ}
    (hM : ‖1 - s‖ ≤ M) (hn : M ≤ (n + 1 : ℕ)) (hn₂ : 1 ≤ n) :
    ‖zetaCorr n s‖ ≤ (M ^ 2 + M) * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) := by
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  let x : ℂ := 1 / (m : ℂ)
  have hm : 0 < m := by dsimp [m]; positivity
  have hx : ‖x‖ = 1 / m := by simp [x, abs_of_pos hm]
  have hx₂ : ‖x‖ ≤ 1 / 2 := by
    rw [hx]
    apply one_div_le_one_div_of_le (by norm_num)
    dsimp [m]
    exact_mod_cast (by omega : 2 ≤ n + 1)
  have hlog : ‖log (1 + x)‖ ≤ 1 / m := by
    have h : 1 ≤ 1 + 1 / m := le_add_of_nonneg_right (one_div_nonneg.mpr hm.le)
    have heq : 1 + x = ((1 + 1 / m : ℝ) : ℂ) := by simp [x]
    rw [heq, ← ofReal_log (by linarith), norm_real, Real.norm_of_nonneg (Real.log_nonneg h)]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / m by positivity)]
  let a := (1 - s) * log (1 + x)
  have ha : ‖a‖ ≤ M / m := by
    rw [norm_mul, div_eq_mul_one_div]
    exact mul_le_mul hM hlog (norm_nonneg _) ((norm_nonneg _).trans hM)
  have ha₁ : ‖a‖ ≤ 1 := ha.trans ((div_le_one hm).mpr hn)
  have herr : ‖log (1 + x) - x‖ ≤ (1 / m) ^ 2 := by
    refine (norm_log_one_add_sub_self_le (hx₂.trans_lt one_half_lt_one)).trans ?_
    have hi : (1 - ‖x‖)⁻¹ ≤ 2 := by
      apply inv_le_comm₀ (by linarith) two_pos |>.mpr
      linarith
    calc
      _ ≤ ‖x‖ ^ 2 * 2 / 2 := by gcongr
      _ = _ := by rw [hx]; ring
  have hsum : ‖exp a - 1 - (1 - s) * x‖ ≤ (M ^ 2 + M) * (1 / m) ^ 2 := by
    rw [show exp a - 1 - (1 - s) * x =
      (exp a - 1 - a) + (1 - s) * (log (1 + x) - x) by dsimp [a]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    calc
      _ ≤ (M / m) ^ 2 + M * (1 / m) ^ 2 :=
        add_le_add ((norm_exp_sub_one_sub_id_le ha₁).trans
          (pow_le_pow_left₀ (norm_nonneg _) ha 2))
          (mul_le_mul hM herr (norm_nonneg _) ((norm_nonneg _).trans hM))
      _ = _ := by ring
  rw [zetaCorr_factor, norm_mul, norm_natCast_cpow_of_pos (by omega : 0 < n + 1), sub_re, one_re]
  change m ^ (1 - s.re) * ‖exp a - 1 - (1 - s) / (m : ℂ)‖ ≤
    (M ^ 2 + M) * m ^ (-(s.re + 1))
  rw [div_eq_mul_one_div]
  refine (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hm.le _)).trans_eq ?_
  have hpow : (1 / m) ^ 2 = m ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hm.le, Real.rpow_two, one_div, inv_pow]
  rw [hpow, mul_left_comm, ← Real.rpow_add hm]
  congr 2
  ring

private theorem zetaNumerator_analytic : AnalyticOnNhd ℂ zetaNumerator (halfPlane 0) := by
  intro s hs
  obtain ⟨a, ha, has⟩ := exists_between (show 0 < s.re from hs)
  let M := ‖1 - s‖ + 1
  let U := halfPlane a ∩ {w : ℂ | ‖1 - w‖ < M}
  have hU : IsOpen U := (isOpen_halfPlane _).inter (isOpen_lt (by fun_prop) continuous_const)
  have hsU : s ∈ U := ⟨has, by dsimp [M]; linarith⟩
  have hg : Summable (fun n : ℕ ↦ (M ^ 2 + M) * ((n + 1 : ℕ) : ℝ) ^ (-(a + 1))) := by
    have h := Real.summable_nat_rpow_inv.mpr (show 1 < a + 1 by linarith)
    simp_rw [← Real.rpow_neg (Nat.cast_nonneg _)] at h
    exact (h.comp_injective ((fun _ _ h ↦ Nat.add_right_cancel h) : Function.Injective (· + 1))).mul_left _
  have hbound : ∀ᶠ n : ℕ in cofinite, ∀ w ∈ U,
      ‖zetaCorr n w‖ ≤ (M ^ 2 + M) * ((n + 1 : ℕ) : ℝ) ^ (-(a + 1)) := by
    rw [Nat.cofinite_eq_atTop]
    obtain ⟨N, hN⟩ := exists_nat_ge M
    filter_upwards [eventually_ge_atTop (max 1 N)] with n hn w hw
    have hNn : N ≤ n + 1 := le_trans ((le_max_right 1 N).trans hn) (Nat.le_succ n)
    have hn' : M ≤ ((n + 1 : ℕ) : ℝ) := hN.trans (by exact_mod_cast hNn)
    refine (zetaCorr_bound n w hw.2.le hn' ((le_max_left _ _).trans hn)).trans ?_
    apply mul_le_mul_of_nonneg_left
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))) (by
        have : a < w.re := hw.1
        linarith)
    · dsimp [M]; positivity
  have hv := (tendstoUniformlyOn_tsum_of_cofinite_eventually hg hbound).tendstoLocallyUniformlyOn
  have hD := hv.differentiableOn (Eventually.of_forall fun _ ↦
    DifferentiableOn.fun_sum fun n _ ↦ (zetaCorr_differentiable n).differentiableOn) hU
  exact analyticAt_const.add (hD.analyticOnNhd hU s hsU)

private theorem zeta_corr_tsum {s : ℂ} (hs : 1 < s.re) :
    zetaNumerator s = (s - 1) * ∑' n : ℕ, (n : ℂ) ^ (-s) := by
  have hS := (natTerm_norm_summable hs).of_norm
  have hS' := (hS.comp_injective ((fun _ _ h ↦ Nat.add_right_cancel h) : Function.Injective (· + 1))).hasSum
  have hA : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h := (tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).comp
      tendsto_natCast_atTop_atTop
    have hh := h.comp (tendsto_add_atTop_nat 1)
    simpa only [dist_zero_right, Function.comp_def, norm_natCast_cpow_of_pos (Nat.succ_pos _),
      sub_re, one_re, neg_sub] using hh
  have hconv := (hS'.tendsto_sum_nat.mul_const (s - 1)).add (hA.sub_const 1)
  have hEq (n : ℕ) : (∑ k ∈ Finset.range n, zetaCorr k s) =
      (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ) ^ (-s)) * (s - 1) +
        (((n + 1 : ℕ) : ℂ) ^ (1 - s) - 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, zetaCorr]
      simp only [add_assoc, one_add_one_eq_two]
      ring
  have hnormSum : Summable (fun n ↦ ‖zetaCorr n s‖) := by
    let M := ‖1 - s‖ + 1
    have h := Real.summable_nat_rpow_inv.mpr (show 1 < s.re + 1 by linarith)
    simp_rw [← Real.rpow_neg (Nat.cast_nonneg _)] at h
    have h' := (h.comp_injective ((fun _ _ h ↦ Nat.add_right_cancel h) : Function.Injective (· + 1))).mul_left (M ^ 2 + M)
    apply h'.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    obtain ⟨N, hN⟩ := exists_nat_ge M
    filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
    have hNn : N ≤ n + 1 := le_trans ((le_max_right 1 N).trans hn) (Nat.le_succ n)
    simpa only [norm_norm, Function.comp_def] using zetaCorr_bound n s
      (M := M) (by dsimp [M]; linarith) (hN.trans (by exact_mod_cast hNn))
      ((le_max_left _ _).trans hn)
  have hEqSum := tendsto_nhds_unique hnormSum.of_norm.hasSum.tendsto_sum_nat (hconv.congr fun n ↦ (hEq n).symm)
  have hShift : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s)) =
      (∑' n : ℕ, (n : ℂ) ^ (-s)) := by
    rw [hS.tsum_eq_zero_add]
    simp [Complex.ne_zero_of_one_lt_re hs]
  unfold zetaNumerator
  rw [hEqSum]
  simp only [Function.comp_def, hShift]
  ring

private theorem zeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    zeta s = ∑' n : ℕ, (n : ℂ) ^ (-s) := by
  have hne : s - 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re (sub_eq_zero.mp h)
    simp at h'
    linarith
  rw [zeta, zeta_corr_tsum hs, mul_comm, mul_div_cancel_right₀ _ hne]

/- Absolute convergence identifies the original Dirichlet series with its Euler product. -/

private theorem coefficient_mul (z : ℂ) {m n : ℕ} (h : m.Coprime n) :
    coefficient z (m * n) = coefficient z m * coefficient z n := by
  unfold coefficient
  by_cases hm : Squarefree m <;> by_cases hn : Squarefree n <;>
    simp [Nat.squarefree_mul h, hm, hn, h.primeFactors_mul,
      Finset.card_union_of_disjoint h.disjoint_primeFactors, pow_add]

private theorem term_mul (z s : ℂ) {m n : ℕ} (h : m.Coprime n) :
    coefficient z (m * n) * ((m * n : ℕ) : ℂ) ^ (-s) =
      (coefficient z m * (m : ℂ) ^ (-s)) * (coefficient z n * (n : ℂ) ^ (-s)) := by
  rw [coefficient_mul z h, Nat.cast_mul]
  have hc : ((m : ℂ) * (n : ℂ)) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
    simpa only [ofReal_natCast] using
      mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) (-s)
  rw [hc]
  ring

private theorem term_prime_pow_ge_two (z s : ℂ) {p j : ℕ} (hp : p.Prime) (hj : 2 ≤ j) :
    coefficient z (p ^ j) * ((p ^ j : ℕ) : ℂ) ^ (-s) = 0 := by
  have h : ¬Squarefree (p ^ j) := by
    rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
    omega
  simp [coefficient, h]

private theorem tsum_two_terms {R : Type*} [NormedAddCommGroup R] (f : ℕ → R)
    (h : ∀ j, 2 ≤ j → f j = 0) : ∑' j, f j = f 0 + f 1 := by
  rw [tsum_eq_sum (s := Finset.range 2) (fun j hj ↦ h j (not_lt.mp (fun hj' ↦ hj (Finset.mem_range.mpr hj'))))]
  simp [Finset.sum_range_succ]

private theorem term_hasProd (z s : ℂ) (hs : 1 < s.re) :
    HasProd (fun p ↦ 1 + z * primeTerm p s) (dirichletSeries z s) := by
  classical
  let f : ℕ → ℂ := fun n ↦ coefficient z n * (n : ℂ) ^ (-s)
  have hf₀ : f 0 = 0 := by simp [f, coefficient]
  have hf₁ : f 1 = 1 := by simp [f, coefficient]
  have hmul {m n : ℕ} (h : m.Coprime n) : f (m * n) = f m * f n := term_mul z s h
  have hfprime {p : ℕ} (hp : p.Prime) : f p = z * (p : ℂ) ^ (-s) := by
    simp [f, coefficient, hp.squarefree, hp.primeFactors]
  have htail {p j : ℕ} (hp : p.Prime) (hj : 2 ≤ j) : f (p ^ j) = 0 :=
    term_prime_pow_ge_two z s hp hj
  let u : Nat.Primes → ℝ := fun p ↦ ‖z‖ * ‖primeTerm p s‖
  have hu : Summable u := by
    simpa only [u, primeTerm_norm] using (summable_prime_rpow hs).mul_left ‖z‖
  have hnorm (p : Nat.Primes) : ‖f p‖ = u p := by
    rw [hfprime p.prop, norm_mul]
    rfl
  have hnormsum : Summable (‖f ·‖) := by
    apply summable_of_sum_le (c := Real.exp (∑' p, u p)) (fun n ↦ norm_nonneg _)
    intro T
    let S := T.biUnion Nat.primeFactors
    let A := Nat.factoredNumbers S
    have hTA : ∀ n ∈ T, n ≠ 0 → n ∈ A := by
      intro n hn hn₀
      exact Nat.mem_factoredNumbers_of_primeFactors_subset hn₀
        (fun p hp ↦ Finset.mem_biUnion.mpr ⟨n, hn, hp⟩)
    have hsumprime {p : ℕ} (hp : p.Prime) : Summable (fun j : ℕ ↦ ‖f (p ^ j)‖) := by
      apply summable_of_ne_finset_zero (s := Finset.range 2)
      intro j hj
      simp [htail hp (not_lt.mp (fun hj' ↦ hj (Finset.mem_range.mpr hj')))]
    have hsumlocal {p : ℕ} (hp : p.Prime) : (∑' j : ℕ, ‖f (p ^ j)‖) = 1 + u ⟨p, hp⟩ := by
      rw [tsum_two_terms _ (fun j hj ↦ by rw [htail hp hj, norm_zero])]
      simp [hf₁, hnorm ⟨p, hp⟩]
    have hnormmul {m n : ℕ} (h : m.Coprime n) :
        ‖f (m * n)‖ = ‖f m‖ * ‖f n‖ := by rw [hmul h, norm_mul]
    obtain ⟨hA, hprod⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      (f := (‖f ·‖)) (by simp [hf₁]) @hnormmul (fun hp ↦ by simpa using hsumprime hp) S
    have hprod' : (∑' n : A, ‖f n‖) = ∏ p ∈ S.subtype Nat.Prime, (1 + u p) := by
      rw [hprod.tsum_eq]
      rw [← Finset.prod_subtype_eq_prod_filter (s := S) (p := Nat.Prime)
        (fun p : ℕ ↦ ∑' j : ℕ, ‖f (p ^ j)‖)]
      exact Finset.prod_congr rfl fun p _ ↦ hsumlocal p.prop
    calc
      ∑ n ∈ T, ‖f n‖ = ∑ n ∈ T.subtype (fun n ↦ n ∈ A), ‖f n‖ := by
        rw [Finset.sum_subtype_eq_sum_filter (s := T) (p := (· ∈ A)) (‖f ·‖)]
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro n hn hn'
        have hn₀ : n = 0 := by
          by_contra h
          exact hn' (Finset.mem_filter.mpr ⟨hn, hTA n hn h⟩)
        simp [hn₀, hf₀]
      _ ≤ ∑' n : A, ‖f n‖ := hA.of_norm.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
      _ = ∏ p ∈ S.subtype Nat.Prime, (1 + u p) := hprod'
      _ ≤ ∏ p ∈ S.subtype Nat.Prime, Real.exp (u p) :=
        Finset.prod_le_prod (fun p _ ↦ by dsimp [u]; positivity)
          (fun p _ ↦ by simpa [add_comm] using Real.add_one_le_exp (u p))
      _ = Real.exp (∑ p ∈ S.subtype Nat.Prime, u p) := (Real.exp_sum _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        exact Summable.sum_le_tsum (ι := Nat.Primes) (α := ℝ)
          (L := SummationFilter.unconditional Nat.Primes) (f := u)
          (S.subtype Nat.Prime) (fun p _ ↦ by dsimp [u]; positivity) hu
  have hprod := EulerProduct.eulerProduct_hasProd (f := f) hf₁ @hmul hnormsum hf₀
  refine hprod.congr_fun fun p ↦ ?_
  rw [tsum_two_terms _ (fun j hj ↦ htail p.prop hj)]
  simp only [pow_zero, pow_one, hf₁, hfprime p.prop, primeTerm]

private theorem zetaLog_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes ↦ -log (1 - primeTerm p s)) := by
  have h : Summable (fun p : Nat.Primes ↦ ‖primeTerm p s‖) := by
    simpa only [primeTerm_norm] using summable_prime_rpow hs
  exact h.of_norm.clog_one_sub.neg

private theorem zetaLog_exp {s : ℂ} (hs : 1 < s.re) : exp (zetaLog s) = zeta s := by
  let f : ℕ →*₀ ℂ := {
    toFun n := (n : ℂ) ^ (-s)
    map_zero' := by simp [Complex.ne_zero_of_one_lt_re hs]
    map_one' := by simp
    map_mul' m n := by
      simpa only [Nat.cast_mul, ofReal_natCast] using
        mul_cpow_ofReal_nonneg m.cast_nonneg n.cast_nonneg (-s) }
  rw [zeta_eq_tsum hs]
  exact EulerProduct.exp_tsum_primes_log_eq_tsum (f := f) (natTerm_norm_summable hs)
private theorem two_re (s : ℂ) : (2 * s).re = 2 * s.re := by simp [mul_re]

private theorem zetaLog_differentiableAt {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ zetaLog s := by
  obtain ⟨a, ha, has⟩ := exists_between hs
  apply DifferentiableOn.differentiableAt (s := halfPlane a) _ ((isOpen_halfPlane _).mem_nhds has)
  unfold zetaLog
  apply differentiableOn_tsum_of_summable_norm ((summable_prime_rpow ha).mul_left (3 / 2)) _
    (isOpen_halfPlane a)
  · intro p w hw
    change a < w.re at hw
    have hnorm := norm_prime_cpow_le_one_half p (ha.trans hw)
    have hb := norm_log_one_add_half_le_self (z := -primeTerm p w) (by simpa [primeTerm] using hnorm)
    rw [norm_neg, sub_eq_add_neg]
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [norm_neg, primeTerm_norm]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le)
      (neg_le_neg hw.le)
  · intro p w hw
    have h : 1 - primeTerm p w ∈ slitPlane := by
      rw [sub_eq_add_neg]
      apply mem_slitPlane_of_norm_lt_one
      rw [norm_neg]
      exact primeTerm_norm_lt_one p (by change a < w.re at hw; linarith)
    exact ((((differentiableAt_const (1 : ℂ)).sub
      (primeTerm_differentiable p).differentiableAt).clog h).neg).differentiableWithinAt

private theorem formula_eq_series (z s : ℂ) (hs : s ∈ halfPlane 1) :
    dirichletSeries z s = formula z s (zetaLog s) (zetaLog (2 * s)) := by
  have hs₂ : 1 < (2 * s).re := by rw [two_re]; change 1 < s.re at hs; linarith
  have hR := (remainder_hasProd z).hasProd (x := s) (show s ∈ halfPlane (1 / 3) by
    change 1 < s.re at hs
    exact lt_trans (by norm_num) hs)
  have hlogs := ((zetaLog_summable hs).hasSum.mul_left z).sub
    ((zetaLog_summable hs₂).hasSum.mul_left (exponentTwo z))
  have hp := hR.mul hlogs.cexp
  have heq (p : Nat.Primes) :
      correction z (primeTerm p s) *
          exp (z * -log (1 - primeTerm p s) -
            exponentTwo z * -log (1 - primeTerm p (2 * s))) =
        1 + z * primeTerm p s := by
    unfold correction
    rw [primeTerm_two, mul_assoc, ← exp_add]
    ring_nf
    simp [add_comm]
  exact (term_hasProd z s hs).unique (hp.congr_fun fun p ↦ (heq p).symm)

/- Continuous lifts of the logarithms give compatible holomorphic germs along each path. -/

private theorem zeta_analyticAt {s : ℂ} (hr : 0 < s.re) (hne : s ≠ 1) :
    AnalyticAt ℂ zeta s := (zetaNumerator_analytic s hr).div
  (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hne)

private theorem continuationDomain_isOpen : IsOpen continuationDomain := by
  rw [isOpen_iff_mem_nhds]
  intro s hs
  have h₁ := isOpen_compl_singleton.mem_nhds (show s ∈ ({1} : Set ℂ)ᶜ from hs.2.1)
  have h₂ : ∀ᶠ w in 𝓝 s, 2 * w ≠ (1 : ℂ) :=
    (show ContinuousAt (fun w : ℂ ↦ 2 * w) s by fun_prop).eventually_ne hs.2.2.1
  have h₃ := (zeta_analyticAt (lt_trans (by norm_num) hs.1) hs.2.1).continuousAt.eventually_ne hs.2.2.2.1
  have h₄ := ((zeta_analyticAt (by
    rw [two_re]; have h : 1 / 3 < s.re := hs.1; linarith) hs.2.2.1).continuousAt.comp
    (show ContinuousAt (fun w : ℂ ↦ 2 * w) s by fun_prop)).eventually_ne hs.2.2.2.2
  filter_upwards [(isOpen_halfPlane _).mem_nhds hs.1, h₁, h₂, h₃, h₄] with w hw a b c d
  exact ⟨hw, a, b, c, d⟩

private def zetaZeros : Set ℂ := zetaNumerator ⁻¹' {0} ∩ halfPlane 0

private theorem zetaZeros_countable : zetaZeros.Countable := by
  have h₂ : 1 < (2 : ℂ).re := by norm_num
  have hZ : zeta 2 ≠ 0 := zetaLog_exp h₂ ▸ exp_ne_zero _
  have hN : zetaNumerator 2 ≠ 0 := by
    intro hh
    exact hZ (by simp [zeta, hh])
  have hc : Convex ℝ (halfPlane 0) := by
    intro x hx y hy a b ha hb hab
    change (0 : ℝ) < (a • x + b • y).re
    rw [add_re, smul_re, smul_re, smul_eq_mul, smul_eq_mul]
    change 0 < x.re at hx
    change 0 < y.re at hy
    calc
      0 < min x.re y.re := lt_min hx hy
      _ = a * min x.re y.re + b * min x.re y.re := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  obtain hzero | hgood := zetaNumerator_analytic.eqOn_zero_or_eventually_ne_zero_of_preconnected
    hc.isPreconnected
  · exact (hN (hzero (show (2 : ℂ) ∈ halfPlane 0 by change 0 < (2 : ℂ).re; norm_num))).elim
  have hd : IsDiscrete zetaZeros := by
    apply isDiscrete_of_codiscreteWithin
    exact hgood
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hd

private def badHeights : Set ℝ :=
  ({0} : Set ℝ) ∪ Complex.im '' zetaZeros ∪
    (fun w : ℂ ↦ w.im / 2) '' zetaZeros

private theorem badHeights_countable : badHeights.Countable :=
  ((countable_singleton _).union (zetaZeros_countable.image _)).union
    (zetaZeros_countable.image _)

private theorem mem_domain_of_good_height {w : ℂ} (hw : w ∈ halfPlane (1 / 3))
    (hy : w.im ∉ badHeights) : w ∈ continuationDomain := by
  have h₁ : w ≠ 1 := by
    rintro rfl
    exact hy (Or.inl (Or.inl (by simp)))
  have h₂ : 2 * w ≠ 1 := by
    intro heq
    apply hy
    left; left
    have h := congrArg Complex.im heq
    simp [Complex.mul_im] at h
    simpa using h
  refine ⟨hw, h₁, h₂, ?_, ?_⟩
  · intro heq
    have hn := (div_eq_zero_iff.mp heq).resolve_right (sub_ne_zero.mpr h₁)
    exact hy (Or.inl (Or.inr ⟨w, ⟨hn, (lt_trans (by norm_num : (0 : ℝ) < 1 / 3) hw)⟩, rfl⟩))
  · intro heq
    apply hy
    right
    have hn := (div_eq_zero_iff.mp heq).resolve_right (sub_ne_zero.mpr h₂)
    have hr : 2 * w ∈ halfPlane 0 := by
      change 0 < (2 * w).re
      rw [two_re]
      change 1 / 3 < w.re at hw
      linarith
    exact ⟨2 * w, ⟨hn, hr⟩, by simp [Complex.mul_im]⟩

private theorem domain_accessible (s : ℂ) (hs : s ∈ continuationDomain) :
    ∃ a ∈ halfPlane 1, JoinedIn continuationDomain a s := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp continuationDomain_isOpen s hs
  have hd := badHeights_countable.dense_compl ℝ
  obtain ⟨y, hy, hyball⟩ :=
    Metric.mem_closure_iff.mp (hd s.im) ε hε
  let t : ℂ := s + ((y - s.im : ℝ) : ℂ) * Complex.I
  have ht_re : t.re = s.re := by simp [t, add_re, mul_re]
  have ht_im : t.im = y := by simp [t, add_im, mul_im]
  have ht_ball : t ∈ Metric.ball s ε := by
    change dist t s < ε
    rw [dist_eq_norm, show t - s = ((y - s.im : ℝ) : ℂ) * Complex.I by dsimp [t]; ring,
      norm_mul, norm_I, mul_one, norm_real, ← dist_eq_norm, dist_comm]
    exact hyball
  let a : ℂ := 2 + (y : ℂ) * Complex.I
  have ha_re : a.re = 2 := by simp [a, add_re, mul_re]
  have ha_im : a.im = y := by simp [a, add_im, mul_im]
  refine ⟨a, by change 1 < a.re; rw [ha_re]; norm_num, ?_⟩
  have hA : JoinedIn continuationDomain a t := by
    apply JoinedIn.of_segment_subset
    rintro w ⟨u, v, hu, hv, huv, rfl⟩
    apply mem_domain_of_good_height
    · change (1 : ℝ) / 3 < (u • a + v • t).re
      rw [add_re, smul_re, smul_re, ha_re, ht_re, smul_eq_mul, smul_eq_mul]
      have hsr : 1 / 3 < s.re := hs.1
      calc
        _ < min 2 s.re := lt_min (by norm_num) hsr
        _ = u * min 2 s.re + v * min 2 s.re := by rw [← add_mul, huv, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hv)
    · rw [add_im, smul_im, smul_im, ha_im, ht_im, smul_eq_mul, smul_eq_mul, ← add_mul, huv, one_mul]
      exact hy
  have hB : JoinedIn continuationDomain t s :=
    (JoinedIn.of_segment_subset
      ((convex_ball s ε).segment_subset ht_ball (Metric.mem_ball_self hε))).mono hball
  exact hA.trans hB

private theorem domain_meets_left :
    ∃ s ∈ continuationDomain, s.re < 1 / 2 := by
  obtain ⟨y, hy⟩ := (badHeights_countable.dense_compl ℝ).nonempty
  let w : ℂ := (5 / 12 : ℂ) + (y : ℂ) * Complex.I
  have hr : w.re = 5 / 12 := by simp [w, add_re, mul_re]
  have hi : w.im = y := by simp [w, add_im, mul_im]
  exact ⟨w, mem_domain_of_good_height (by change 1 / 3 < w.re; rw [hr]; norm_num)
    (fun h ↦ hy (hi ▸ h)), by rw [hr]; norm_num⟩

private theorem local_log_unique {α : Type*} [TopologicalSpace α] {x : α} {f g : α → ℂ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hfg : f x = g x)
    (he : ∀ᶠ w in 𝓝 x, exp (f w) = exp (g w)) : f =ᶠ[𝓝 x] g := by
  have h : Tendsto (fun w ↦ (f w - g w).im) (𝓝 x) (𝓝 0) := by
    have hh := (continuous_im.continuousAt.comp (hf.sub hg)).tendsto
    simpa [Function.comp_def, Pi.sub_apply, hfg] using hh
  filter_upwards [he, h.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)] with w hw hstrip
  have hexp : exp (f w - g w) = 1 := by rw [exp_sub, hw, div_self (exp_ne_zero _)]
  have hh := log_exp hstrip.1 hstrip.2.le
  rw [hexp, log_one] at hh
  exact sub_eq_zero.mp hh.symm

private noncomputable def localLog (f : ℂ → ℂ) (x l w : ℂ) : ℂ :=
  l + log (f w / f x)

private theorem localLog_value {f : ℂ → ℂ} {x : ℂ} (hx : f x ≠ 0) (l : ℂ) :
    localLog f x l x = l := by simp [localLog, hx]

private theorem localLog_analytic {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (hx : f x ≠ 0) (l : ℂ) : AnalyticAt ℂ (localLog f x l) x :=
  analyticAt_const.add ((hf.div analyticAt_const hx).clog (by
    change f x / f x ∈ slitPlane
    rw [div_self hx]
    exact one_mem_slitPlane))

private theorem localLog_exp {f : ℂ → ℂ} {x l : ℂ} (hf : ContinuousAt f x)
    (hx : f x ≠ 0) (hl : exp l = f x) :
    ∀ᶠ w in 𝓝 x, exp (localLog f x l w) = f w := by
  filter_upwards [hf.eventually_ne hx] with w hw
  rw [localLog, exp_add, hl, exp_log (div_ne_zero hw hx)]
  field_simp

private theorem localLog_agrees {f : ℂ → ℂ} {γ l : C(unitInterval, ℂ)}
    (hf : ∀ t, AnalyticAt ℂ f (γ t)) (hn : ∀ t, f (γ t) ≠ 0)
    (hl : ∀ t, exp (l t) = f (γ t)) (t : unitInterval) :
    ∀ᶠ u in 𝓝 t, localLog f (γ u) (l u) =ᶠ[𝓝 (γ u)] localLog f (γ t) (l t) := by
  let L := localLog f (γ t) (l t)
  have ha := localLog_analytic (hf t) (hn t) (l t)
  have he := localLog_exp (hf t).continuousAt (hn t) (hl t)
  have hγ : Tendsto γ (𝓝 t) (𝓝 (γ t)) := γ.continuous.continuousAt
  have hval : l =ᶠ[𝓝 t] fun u ↦ L (γ u) :=
    local_log_unique l.continuous.continuousAt (ha.continuousAt.comp (by fun_prop))
      (localLog_value (hn t) (l t)).symm
      (by filter_upwards [hγ.eventually he] with u hu; exact (hl u).trans hu.symm)
  filter_upwards [hval, hγ.eventually ha.eventually_analyticAt,
    hγ.eventually (eventually_eventually_nhds.mpr he)] with u hu hua hue
  refine local_log_unique (localLog_analytic (hf u) (hn u) (l u)).continuousAt
    hua.continuousAt ((localLog_value (hn u) (l u)).trans hu) ?_
  filter_upwards [localLog_exp (hf u).continuousAt (hn u) (hl u), hue] with w hw hw'
  exact hw.trans hw'.symm

private theorem lift_zeta_log {γ : C(unitInterval, ℂ)} {f : ℂ → ℂ} {b : ℂ}
    (h : ∀ t, AnalyticAt ℂ f (γ t)) (hn : ∀ t, f (γ t) ≠ 0)
    (hb : exp b = f (γ 0)) :
    ∃ l : C(unitInterval, ℂ), l 0 = b ∧ ∀ t, exp (l t) = f (γ t) := by
  let F : unitInterval → ℂ := f ∘ γ
  have hFn (x : unitInterval) : F x ≠ 0 := hn x
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t ↦
    (h t).continuousAt.comp γ.continuous.continuousAt
  let V (x : unitInterval) : Set unitInterval := {t | F t / F x ∈ slitPlane}
  have hV (x : unitInterval) : IsOpen (V x) :=
    isOpen_slitPlane.preimage (hF.div_const _)
  have hx (x : unitInterval) : x ∈ V x := by
    change F x / F x ∈ slitPlane
    rw [div_self (hFn x)]
    exact one_mem_slitPlane
  obtain ⟨t, ht₀, hmono, ⟨nMax, hnMax⟩, hcover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hV
      (fun x _ ↦ mem_iUnion.mpr ⟨x, hx x⟩)
  have hsteps (n : ℕ) : ∃ l : unitInterval → ℂ,
      ContinuousOn l (Icc 0 (t n)) ∧ (Icc 0 (t n)).EqOn (exp ∘ l) F ∧ l 0 = b := by
    induction n with
    | zero =>
      refine ⟨fun _ ↦ b, continuousOn_const, ?_, rfl⟩
      intro u hu
      rw [ht₀, Icc_self, mem_singleton_iff] at hu
      subst u
      exact hb
    | succ n ih =>
      obtain ⟨l, hl, he, hl₀⟩ := ih
      obtain ⟨x, hseg⟩ := hcover n
      have h0n : 0 ≤ t n := ht₀ ▸ hmono n.zero_le
      let L : unitInterval → ℂ := fun u ↦
        l (t n) + (log (F u / F x) - log (F (t n) / F x))
      have hLc : ContinuousOn L (V x) := by
        have hh : ContinuousOn (fun u ↦ log (F u / F x)) (V x) :=
          ((hF.div_const _).continuousOn).clog (fun _ hu ↦ hu)
        exact continuousOn_const.add (hh.sub continuousOn_const)
      have hLexp (u : unitInterval) : exp (L u) = F u := by
        have hexp : exp (l (t n)) = F (t n) := he ⟨h0n, le_rfl⟩
        unfold L
        rw [exp_add, exp_sub, hexp, exp_log (div_ne_zero (hFn u) (hFn x)),
          exp_log (div_ne_zero (hFn (t n)) (hFn x))]
        field_simp [hFn x, hFn (t n)]
      refine ⟨fun u ↦ if u ≤ t n then l u else L u,
        ContinuousOn.if (fun u hu ↦ ?_) (hl.mono fun _ hu ↦ ?_) ?_, ?_, ?_⟩
      · cases frontier_Iic_subset _ hu.2
        simp [L]
      · rw [closure_le_eq continuous_id' continuous_const] at hu
        exact ⟨hu.1.1, hu.2⟩
      · apply hLc.mono
        intro u hu
        have hclosed : IsClosed {v : unitInterval | t n ≤ v} :=
          isClosed_le continuous_const continuous_id
        have hsub : closure {v : unitInterval | ¬v ≤ t n} ⊆ {v | t n ≤ v} :=
          closure_minimal (fun v hv ↦ le_of_lt (lt_of_not_ge hv)) hclosed
        exact hseg ⟨hsub hu.2, hu.1.2⟩
      · intro u hu
        change exp (if u ≤ t n then l u else L u) = F u
        split_ifs with hle
        · exact he ⟨hu.1, hle⟩
        · exact hLexp u
      · simpa only [if_pos h0n] using hl₀
  obtain ⟨l, hl, he, hl₀⟩ := hsteps nMax
  rw [hnMax _ le_rfl] at hl he
  have hI : Icc (0 : unitInterval) 1 = univ := by
    ext u
    exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨bot_le, le_top⟩⟩
  rw [hI, continuousOn_univ] at hl
  exact ⟨⟨l, hl⟩, hl₀, fun u ↦ he ⟨bot_le, le_top⟩⟩

private theorem continues (z : ℂ) (γ : C(unitInterval, ℂ)) (h₀ : γ 0 ∈ halfPlane 1)
    (hγ : ∀ t, γ t ∈ continuationDomain) : ContinuesAlong z γ := by
  let f₁ := zeta
  let f₂ : ℂ → ℂ := fun w ↦ zeta (2 * w)
  have hf₁ (t : unitInterval) : AnalyticAt ℂ f₁ (γ t) :=
    zeta_analyticAt (lt_trans (by norm_num) (hγ t).1) (hγ t).2.1
  have hf₂ (t : unitInterval) : AnalyticAt ℂ f₂ (γ t) :=
    (zeta_analyticAt (by
      rw [two_re]; have hh : 1 / 3 < (γ t).re := (hγ t).1; linarith) (hγ t).2.2.1).comp
      (analyticAt_const.mul analyticAt_id)
  have hn₁ (t : unitInterval) : f₁ (γ t) ≠ 0 := (hγ t).2.2.2.1
  have hn₂ (t : unitInterval) : f₂ (γ t) ≠ 0 := (hγ t).2.2.2.2
  have h₂₀ : 1 < (2 * γ 0).re := by
    rw [two_re]
    change 1 < (γ 0).re at h₀
    linarith
  obtain ⟨l₁, hl₁, he₁⟩ := lift_zeta_log hf₁ hn₁ (zetaLog_exp h₀)
  obtain ⟨l₂, hl₂, he₂⟩ := lift_zeta_log hf₂ hn₂ (zetaLog_exp h₂₀)
  let L₁ : unitInterval → ℂ → ℂ := fun t ↦ localLog f₁ (γ t) (l₁ t)
  let L₂ : unitInterval → ℂ → ℂ := fun t ↦ localLog f₂ (γ t) (l₂ t)
  let G : unitInterval → ℂ → ℂ := fun t w ↦ formula z w (L₁ t w) (L₂ t w)
  refine ⟨l₁, l₂, G, hl₁, hl₂, ?_, fun t ↦ ⟨he₁ t, he₂ t, ?_, ?_, ?_⟩⟩
  · have hs : ∀ᶠ w in 𝓝 (γ 0), w ∈ halfPlane 1 := (isOpen_halfPlane _).mem_nhds h₀
    have hs₂ : ∀ᶠ w in 𝓝 (γ 0), 1 < (2 * w).re := hs.mono (fun w hw ↦ by
      change 1 < w.re at hw
      rw [two_re]
      linarith)
    have hh₁ : L₁ 0 =ᶠ[𝓝 (γ 0)] zetaLog := by
      refine local_log_unique (localLog_analytic (hf₁ 0) (hn₁ 0) (l₁ 0)).continuousAt
        (zetaLog_differentiableAt h₀).continuousAt ((localLog_value (hn₁ 0) _).trans hl₁) ?_
      filter_upwards [localLog_exp (hf₁ 0).continuousAt (hn₁ 0) (he₁ 0), hs] with w hw hw'
      exact hw.trans (zetaLog_exp hw').symm
    have hh₂ : L₂ 0 =ᶠ[𝓝 (γ 0)] fun w ↦ zetaLog (2 * w) := by
      refine local_log_unique (localLog_analytic (hf₂ 0) (hn₂ 0) (l₂ 0)).continuousAt
        ((zetaLog_differentiableAt h₂₀).continuousAt.comp (by fun_prop))
        ((localLog_value (hn₂ 0) _).trans hl₂) ?_
      filter_upwards [localLog_exp (hf₂ 0).continuousAt (hn₂ 0) (he₂ 0), hs₂] with w hw hw'
      exact hw.trans (zetaLog_exp hw').symm
    filter_upwards [hh₁, hh₂, hs] with w hw₁ hw₂ hw
    change formula z w (L₁ 0 w) (L₂ 0 w) = dirichletSeries z w
    rw [hw₁, hw₂, formula_eq_series z w hw]
  · have hA := remainder_analytic z (γ t) (hγ t).1
    have hB := localLog_analytic (hf₁ t) (hn₁ t) (l₁ t)
    have hC := localLog_analytic (hf₂ t) (hn₂ t) (l₂ t)
    exact hA.mul ((analyticAt_const.mul hB).sub (analyticAt_const.mul hC)).cexp
  · change formula z (γ t) (localLog f₁ (γ t) (l₁ t) (γ t))
      (localLog f₂ (γ t) (l₂ t) (γ t)) = _
    rw [localLog_value (hn₁ t), localLog_value (hn₂ t)]
  · filter_upwards [localLog_agrees hf₁ hn₁ he₁ t, localLog_agrees hf₂ hn₂ he₂ t] with u hu₁ hu₂
    filter_upwards [hu₁, hu₂] with w hw₁ hw₂
    change formula z w (localLog f₁ (γ u) (l₁ u) w) (localLog f₂ (γ u) (l₂ u) w) =
      formula z w (localLog f₁ (γ t) (l₁ t) w) (localLog f₂ (γ t) (l₂ t) w)
    rw [hw₁, hw₂]

end OMA.S_mo_216323

open OMA.S_mo_216323 in
theorem OMA.solution : type_of% @OMA.S_mo_216323.main :=
  ⟨zetaNumerator_analytic, fun _ hs ↦ zeta_eq_tsum hs, domain_accessible, domain_meets_left,
    fun z ↦ ⟨remainder_hasProd z, remainder_analytic z,
      fun s hs ↦ ⟨term_hasProd z s hs, formula_eq_series z s hs⟩, continues z⟩⟩
