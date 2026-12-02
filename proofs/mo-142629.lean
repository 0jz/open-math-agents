import OMAStatements.S_mo_142629

open Complex Filter Set Finset
open scoped Topology

namespace OMA.S_mo_142629

noncomputable def base (w : ℂ) (n : ℕ) : ℂ := ((n : ℂ) + 1) ^ (-w)
noncomputable def pairTerm (w : ℂ) (n : ℕ) : ℂ := base w (2*n) - base w (2*n+1)
noncomputable def etaPair (w : ℂ) : ℂ := ∑' n, pairTerm w n

lemma bound_pair (w : ℂ) (hw : 0 < w.re) (n : ℕ) :
    ‖pairTerm w n‖ ≤ ‖w‖ * ((n : ℝ) + 1) ^ (-w.re - 1) := by
  let a : ℝ := 2 * (n : ℝ) + 1
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ (-w)
  let f' : ℝ → ℂ := fun x => -w * (x : ℂ) ^ (-w-1)
  have hd (x : ℝ) (hx : x ∈ Set.Ici a) : HasDerivWithinAt f (f' x) (Set.Ici a) x := by
    have hp : 0 < x := lt_of_lt_of_le (by dsimp [a]; positivity) hx
    exact ((Complex.hasStrictDerivAt_cpow_const (c := -w)
      (Complex.ofReal_mem_slitPlane.mpr hp)).hasDerivAt.comp_ofReal).hasDerivWithinAt
  have hb (x : ℝ) (hx : x ∈ Set.Ici a) :
      ‖f' x‖ ≤ ‖w‖ * ((n : ℝ) + 1) ^ (-w.re - 1) := by
    have hnx : (n : ℝ) + 1 ≤ x := le_trans (by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]) hx
    have hp : 0 < x := lt_of_lt_of_le (by positivity) hnx
    simp only [f', norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hp, sub_re, neg_re, one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hnx (by linarith)) (norm_nonneg _)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Ici a)
    (x := a + 1) (y := a) (by simp) (by simp)
  have hdist : ‖a - (a + 1)‖ = 1 := by rw [show a - (a+1) = -1 by ring]; simp
  rw [hdist, mul_one] at h
  convert h using 1
  simp only [pairTerm, base, f, a, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast]

lemma bound_summable (r M : ℝ) (hr : 0 < r) :
    Summable fun n : ℕ => M * ((n : ℝ) + 1) ^ (-r-1) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-r-1)) := Real.summable_nat_rpow.mpr (by linarith)
  exact ((summable_nat_add_iff 1).mpr h).mul_left M |>.congr (by simp)

lemma base_diff (n : ℕ) : Differentiable ℂ (fun w => base w n) := by
  exact differentiable_id.neg.const_cpow (.inl (by exact_mod_cast Nat.succ_ne_zero n))

lemma eta_diff : DifferentiableOn ℂ etaPair {w | 0 < w.re} := by
  intro z hz
  change 0 < z.re at hz
  let r := z.re / 2
  let M := ‖z‖ + 1
  let U : Set ℂ := {w | r < w.re} ∩ Metric.ball 0 M
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hzU : z ∈ U := ⟨by dsimp [r]; linarith, by simp [M, Metric.mem_ball, dist_zero_right]⟩
  have hd : DifferentiableOn ℂ etaPair U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (bound_summable r M (by dsimp [r]; linarith))
      (fun n => ((base_diff (2*n)).sub (base_diff (2*n+1))).differentiableOn) hU ?_
    intro n w hw
    have hwr : r < w.re := hw.1
    have hwp : 0 < w.re := by dsimp [r] at hwr; linarith
    have hwM : ‖w‖ ≤ M := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw.2)
    exact (bound_pair w hwp n).trans (mul_le_mul hwM
      (Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)) (Real.rpow_nonneg (by positivity) _) (by positivity))
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

lemma base_abs (w : ℂ) (hw : 1 < w.re) : Summable (base w) := by
  exact ((summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hw)).congr
    (by intro n; simp [base, Complex.cpow_neg, one_div])

lemma base_zeta (w : ℂ) (hw : 1 < w.re) : ∑' n, base w n = riemannZeta w := by
  simp [base, Complex.cpow_neg, ← one_div, zeta_eq_tsum_one_div_nat_add_one_cpow hw]

lemma base_odd (w : ℂ) (n : ℕ) : base w (2*n+1) = (2 : ℂ)^(-w) * base w n := by
  have h : ((↑(2*n+1) : ℂ) + 1) = ((2 : ℝ) : ℂ) * (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  simpa only [base, h, Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_natCast] using
    (Complex.mul_cpow_ofReal_nonneg (a := 2) (b := (n : ℝ)+1) (by norm_num) (by positivity) (-w))

lemma eta_right (w : ℂ) (hw : 1 < w.re) :
    etaPair w = (1 - (2 : ℂ) ^ (1-w)) * riemannZeta w := by
  have he : Summable (fun n : ℕ => base w (2*n)) :=
    (base_abs w hw).comp_injective (by intro a b h; change 2*a = 2*b at h; omega)
  have ho : Summable (fun n : ℕ => base w (2*n+1)) :=
    (base_abs w hw).comp_injective (by intro a b h; change 2*a+1 = 2*b+1 at h; omega)
  have hsum := tsum_even_add_odd he ho
  rw [base_zeta w hw] at hsum
  have ho' : ∑' n, base w (2*n+1) = (2 : ℂ)^(-w) * riemannZeta w := by
    simp only [base_odd, tsum_mul_left, base_zeta w hw]
  rw [ho'] at hsum
  have hpow : (2 : ℂ) ^ (1-w) = 2 * (2 : ℂ)^(-w) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  unfold etaPair pairTerm
  rw [he.tsum_sub ho, ho', hpow]
  linear_combination hsum

lemma eta_identity (w : ℂ) (hw : 0 < w.re) (h1 : w ≠ 1) :
    etaPair w = (1 - (2 : ℂ) ^ (1-w)) * riemannZeta w := by
  let U : Set ℂ := {w | 0 < w.re}
  let f : ℂ → ℂ := fun w => (w-1)*etaPair w
  let g : ℂ → ℂ := fun w => (1 - (2 : ℂ) ^ (1-w))*riemannZeta₁ w
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUC : IsPreconnected U := ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hf : DifferentiableOn ℂ f U := (differentiable_id.sub_const 1).differentiableOn.mul eta_diff
  have hd : Differentiable ℂ (fun z : ℂ => 1-z) := by fun_prop
  have hc : Differentiable ℂ (fun z : ℂ => (2 : ℂ) ^ (1-z)) := hd.const_cpow (.inl (by norm_num))
  have hconst : Differentiable ℂ (fun _ : ℂ => (1 : ℂ)) := differentiable_const 1
  have hg : DifferentiableOn ℂ g U := (hconst.sub hc).differentiableOn.mul differentiable_riemannZeta₁.differentiableOn
  have he : f =ᶠ[𝓝 (2 : ℂ)] g := by
    have H : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})
    filter_upwards [H] with z hz
    have hz1 : z ≠ 1 := fun he => by simp [he] at hz
    simp only [f, g, eta_right z hz, riemannZeta_eq_inv_sub_mul hz1]
    field_simp [sub_ne_zero.mpr hz1]
  have hw' := (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU) hUC
    (show (2 : ℂ) ∈ U by norm_num [U]) he (show w ∈ U from hw)
  change (w-1)*etaPair w = (1 - (2 : ℂ) ^ (1-w))*riemannZeta₁ w at hw'
  apply mul_left_cancel₀ (sub_ne_zero.mpr h1)
  rw [hw', riemannZeta_eq_inv_sub_mul h1]
  field_simp [sub_ne_zero.mpr h1]

lemma conditional_iff {f : ℕ → ℂ} {c : ℂ} :
    HasSum f c (SummationFilter.conditional ℕ) ↔
      Tendsto (fun N => ∑ n ∈ range N, f n) atTop (𝓝 c) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  rfl

lemma base_zero (w : ℂ) (hw : 0 < w.re) : Tendsto (base w) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine ((tendsto_rpow_neg_atTop hw).comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).congr ?_
  intro n
  change ((n : ℝ) + 1) ^ (-w.re) = ‖base w n‖
  rw [base, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]

lemma sum_even (w : ℂ) (N : ℕ) :
    ∑ n ∈ range (2*N), (-1 : ℂ)^n * base w n = ∑ n ∈ range N, pairTerm w n := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    simp [pairTerm, pow_add, pow_mul, sub_eq_add_neg, add_assoc]

lemma alt_sum (w : ℂ) (hw : 0 < w.re) :
    HasSum (fun n => (-1 : ℂ)^n * base w n) (etaPair w) (SummationFilter.conditional ℕ) := by
  have hs : Summable (pairTerm w) := (bound_summable w.re ‖w‖ hw).of_norm_bounded (bound_pair w hw)
  rw [conditional_iff]
  have hd : Tendsto (fun N : ℕ => N/2) atTop atTop := tendsto_atTop.mpr fun b =>
    (eventually_ge_atTop (2*b)).mono fun N hN => by omega
  have hp := hs.hasSum.tendsto_sum_nat.comp hd
  have hd' : Tendsto (fun N : ℕ => 2*(N/2)) atTop atTop := tendsto_atTop.mpr fun b =>
    (eventually_ge_atTop (b+1)).mono fun N hN => by omega
  have hq := (base_zero w hw).comp hd'
  have he : Tendsto (fun N : ℕ => if N % 2 = 0 then 0 else base w (2*(N/2))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hq ε hε] with N hN
    split_ifs
    · simpa using hε
    · exact hN
  have hh := hp.add he
  rw [add_zero] at hh
  refine hh.congr fun N => ?_
  change (∑ n ∈ range (N/2), pairTerm w n) + (if N % 2 = 0 then 0 else base w (2*(N/2))) = _
  rw [← sum_even]
  split_ifs with h
  · rw [add_zero, show 2 * (N/2) = N by omega]
  · conv_rhs => rw [show N = 2 * (N/2) + 1 by omega, sum_range_succ]
    simp [pow_mul]

lemma base_lower (s : ℂ) (n : ℕ) : base (s-1) n = ((n : ℂ) + 1) * base s n := by
  simp only [base]
  rw [show -(s-1) = 1 + -s by ring, Complex.cpow_add _ _ (by exact_mod_cast Nat.succ_ne_zero n), Complex.cpow_one]

lemma base_inv (s : ℂ) (n : ℕ) : (Complex.cpow ((n : ℂ) + 1) s)⁻¹ = base s n :=
  (Complex.cpow_neg _ _).symm

lemma first_eq (s : ℂ) (n : ℕ) : firstTerm s n = s * base s n - (-1 : ℂ)^n * base s n - 2 * ((-1 : ℂ)^n * base (s-1) n) := by
  rw [base_lower]
  unfold firstTerm
  rw [div_eq_mul_inv, base_inv, pow_succ]
  ring

lemma second_eq (s : ℂ) (n : ℕ) : secondTerm s n = s * base s n - (-1 : ℂ)^n * base s n + 2 * ((-1 : ℂ)^n * base (s-1) n) := by
  rw [base_lower]
  unfold secondTerm
  rw [div_eq_mul_inv, base_inv]
  ring

end OMA.S_mo_142629

open OMA.S_mo_142629

theorem OMA.solution : type_of% @OMA.S_mo_142629.main := by
  intro s hs
  have hs' : 0 < (s-1).re := by simpa using sub_pos.mpr hs
  have hbase : HasSum (base s) (∑' n, base s n) (SummationFilter.conditional ℕ) :=
    conditional_iff.mpr (base_abs s hs).hasSum.tendsto_sum_nat
  have hc := (hbase.mul_left s).sub (alt_sum s (by linarith))
  have halt := (alt_sum (s-1) hs').mul_left 2
  have hfirst := (hc.sub halt).congr_fun (first_eq s)
  have hsecond := (hc.add halt).congr_fun (second_eq s)
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr (fun h => by rw [h] at hs; norm_num at hs)
  have hformula (h2 : s ≠ 2) :
      Z s = 2 * (1 - Complex.cpow 2 (2-s)) * riemannZeta (s-1) / (1-s) := by
    have h1 : s - 1 ≠ 1 := by intro h; apply h2; linear_combination h
    unfold Z
    rw [hfirst.tsum_eq, hsecond.tsum_eq, eta_identity (s-1) hs' h1]
    rw [show 1 - (s - 1) = 2 - s by ring]
    change (1 / (2 * (s - 1))) * _ = 2 * (1 - (2 : ℂ) ^ (2 - s)) * riemannZeta (s - 1) / (1 - s)
    rw [show 1 - s = -(s-1) by ring, div_neg]
    field_simp [hsub]
    ring
  refine ⟨hfirst.summable, hsecond.summable, hformula, ?_⟩
  intro hlt
  have h2 : s ≠ 2 := fun h => by simp [h] at hlt
  have hden : 1 - s ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hsub).symm
  have hp : (2 : ℂ) ^ (2-s) ≠ 1 := by
    intro h
    have hn := congrArg norm h
    rw [← Complex.ofReal_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), norm_one] at hn
    have hx : 0 < (2-s).re := by simpa using sub_pos.mpr hlt
    exact (Real.one_lt_rpow (by norm_num) hx).ne' hn
  have hf : 1 - (2 : ℂ) ^ (2-s) ≠ 0 := sub_ne_zero.mpr hp.symm
  rw [hformula h2]
  change 2 * (1 - (2 : ℂ) ^ (2-s)) * riemannZeta (s-1) / (1-s) = 0 ↔ _
  rw [div_eq_zero_iff, mul_eq_zero, mul_eq_zero]
  simp [hden, hf]