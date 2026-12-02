import OMAStatements.S_mo_114714

open Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace OMA.Mo114714

noncomputable def ep (s : ℂ) (x : ℝ) : ℂ := Complex.exp (s * (Real.log x : ℂ))

lemma ep_deriv (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ep s) (s * ep (s - 1) x) x := by
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (Real.hasDerivAt_log hx.ne')).const_mul s).cexp
  simp only [Function.comp_apply, Complex.ofRealCLM_apply] at h
  convert h using 1
  · rfl
  · unfold ep
    rw [sub_mul, one_mul, Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hx,
      Complex.ofReal_inv, div_eq_mul_inv]
    ring

lemma ep_norm (s : ℂ) {x : ℝ} (hx : 0 < x) : ‖ep s x‖ = x ^ s.re := by
  rw [ep, Complex.norm_exp, Complex.mul_re]
  simp [Real.rpow_def_of_pos hx, mul_comm]

lemma ep_cpow (s : ℂ) {x : ℝ} (hx : 0 < x) : ep s x = (x : ℂ) ^ s := by
  rw [ep, Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le, mul_comm]

lemma ep_one (s : ℂ) : ep s 1 = 1 := by simp [ep]

lemma rpow_lim (r : ℝ) (hr : r < 0) : Tendsto (fun n : ℕ => ((n : ℝ)+1)^r) atTop (𝓝 0) := by
  have ht := tendsto_rpow_neg_atTop (neg_pos.mpr hr)
  have t : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t' : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using t.comp (tendsto_add_atTop_nat 1)
  simpa only [neg_neg, Function.comp_def] using ht.comp t'

lemma ep_lim (s : ℂ) (hs : s.re < 0) : Tendsto (fun n : ℕ => ep s ((n : ℝ)+1)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hn (n : ℕ) : ‖ep s ((n : ℝ)+1)‖ = ((n : ℝ)+1) ^ s.re := ep_norm _ (by positivity)
  simp_rw [hn]
  exact rpow_lim _ hs

noncomputable def tr (s : ℂ) (a : ℝ) : ℂ :=
  (s - 1) * ((ep (-s) a + ep (-s) (a+1))/2) + (ep (1-s) (a+1) - ep (1-s) a)

lemma tr_integral (s : ℂ) {a : ℝ} (ha : 0 < a) :
    tr s a = (s-1) * (s*(s+1)) * ∫ x in a..a+1,
      ((x-a)*(a+1-x)/2 : ℝ) * ep (-s-2) x := by
  let w (x : ℝ) : ℂ := ((x-a)*(a+1-x)/2 : ℝ)
  let v (x : ℝ) : ℂ := ((a+1/2-x : ℝ) : ℂ)
  let F (x : ℝ) := (s-1) * (w x * (-s * ep (-s-1) x) - v x * ep (-s) x) + ep (1-s) x
  have hab : a ≤ a+1 := by linarith
  have hpos : ∀ x ∈ uIcc a (a+1), 0 < x := by
    rw [uIcc_of_le hab]
    exact fun x hx => ha.trans_le hx.1
  have hd : ∀ x ∈ uIcc a (a+1), HasDerivAt F ((s-1)*(s*(s+1))*(w x * ep (-s-2) x)) x := by
    intro x hx
    have hX := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)
    change HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x at hX
    have hw : HasDerivAt w (v x) x := by
      convert! (((hX.sub_const (a : ℂ)).mul (hX.const_sub ((a : ℂ)+1))).div_const 2) using 1 <;>
        first | rfl | (funext y; simp [w]) | (simp [v]; ring)
    have hv : HasDerivAt v (-1) x := by
      convert! hX.const_sub ((a : ℂ)+1/2) using 1 <;>
        first | rfl | (funext y; simp [v])
    have h := (((hw.mul ((ep_deriv (-s-1) (hpos x hx)).const_mul (-s))).sub
      (hv.mul (ep_deriv (-s) (hpos x hx)))).const_mul (s-1)).add (ep_deriv (1-s) (hpos x hx))
    rw [show -s - 1 - 1 = -s-2 by ring, show 1-s-1 = -s by ring] at h
    convert! h using 1 <;> first | rfl | ring
  have hi : IntervalIntegrable (fun x => (s-1)*(s*(s+1))*(w x * ep (-s-2) x)) volume a (a+1) := by
    apply ContinuousOn.intervalIntegrable
    have hw : Continuous w := by unfold w; fun_prop
    have he : ContinuousOn (ep (-s-2)) (uIcc a (a+1)) :=
      fun x hx => (ep_deriv _ (hpos x hx)).continuousAt.continuousWithinAt
    exact continuousOn_const.mul (hw.continuousOn.mul he)
  have h := integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_const_mul] at h
  change tr s a = _ * ∫ x in a..a+1, w x * ep (-s-2) x
  rw [h]
  simp [F,w,v,tr]
  ring

noncomputable def B (r : ℝ) (n : ℕ) : ℝ := ∫ x in (n : ℝ)+1..(n : ℝ)+1+1, x ^ (-r-2)

lemma B_integrable (r : ℝ) (n : ℕ) : IntervalIntegrable (fun x : ℝ => x ^ (-r-2)) volume ((n:ℝ)+1) ((n:ℝ)+1+1) := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have h : (n : ℝ)+1 ≤ x := by rw [uIcc_of_le (by linarith)] at hx; exact hx.1
  exact (Real.continuousAt_rpow_const x _ (Or.inl (ne_of_gt (lt_of_lt_of_le (by positivity) h)))).continuousWithinAt

lemma B_nonneg (r : ℝ) (n : ℕ) : 0 ≤ B r n := by
  apply intervalIntegral.integral_nonneg (by linarith)
  exact fun x hx => Real.rpow_nonneg (le_trans (by positivity) hx.1) _

lemma tr_bound (s : ℂ) (r : ℝ) (hr : r ≤ s.re) (n : ℕ) :
    ‖tr s ((n : ℝ)+1)‖ ≤ ‖s-1‖ * (‖s‖ * ‖s+1‖) * (1/8 * B r n) := by
  rw [tr_integral s (by positivity), norm_mul, norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [B, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le (by linarith) _ ((B_integrable r n).const_mul _)
  apply Filter.Eventually.of_forall
  intro x hx
  have hx1 : 1 ≤ x := by
    have hx' := hx.1
    have hn : 0 ≤ (n : ℝ) := by positivity
    linarith
  rw [norm_mul, Complex.norm_real, ep_norm _ (by linarith)]
  have hw : 0 ≤ (x-((n:ℝ)+1))*((n:ℝ)+1+1-x)/2 := by
    apply div_nonneg (mul_nonneg _ _) (by norm_num) <;> linarith [hx.1,hx.2]
  rw [Real.norm_eq_abs, abs_of_nonneg hw]
  apply mul_le_mul _ _ (Real.rpow_nonneg (by linarith) _) (by norm_num)
  · nlinarith [sq_nonneg (x-((n:ℝ)+1)-1/2)]
  · apply Real.rpow_le_rpow_of_exponent_le hx1
    simp only [sub_re, neg_re, re_ofNat]
    linarith

lemma B_hasSum (r : ℝ) (hr : 0 < r) : HasSum (B r) (1/(r+1)) := by
  have hprim (n : ℕ) : B r n = (((n : ℝ)+1+1) ^ (-r-1) - ((n : ℝ)+1) ^ (-r-1)) / (-r-1) := by
    have hzero : (0:ℝ) ∉ uIcc ((n : ℝ)+1) ((n:ℝ)+1+1) := by
      rw [uIcc_of_le (by linarith)]
      intro h
      have hh := h.1
      linarith [Nat.cast_nonneg (α := ℝ) n]
    unfold B
    rw [integral_rpow (Or.inr ⟨by linarith, hzero⟩), show -r-2+1 = -r-1 by ring]
  have hsum (N : ℕ) : ∑ n ∈ Finset.range N, B r n = (((N : ℝ)+1) ^ (-r-1) - 1) / (-r-1) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, hprim]; push_cast; ring
  have he : (1:ℝ)/(-r-1) = -(1/(r+1)) := by rw [show -r-1 = -(r+1) by ring, div_neg]
  have hsm : Summable (B r) := by
    apply summable_of_sum_range_le (c := 1/(r+1)) (B_nonneg r)
    intro N
    rw [hsum, sub_div, he]
    have hh : ((N : ℝ)+1) ^ (-r-1) / (-r-1) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by positivity) _) (by linarith)
    linarith
  have ht := ((rpow_lim (-r-1) (by linarith)).sub_const (1:ℝ)).div_const (-r-1)
  have ht' : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, B r n) atTop (𝓝 (1/(r+1))) := by
    simp_rw [hsum]
    simpa only [zero_sub, neg_div, he, neg_neg] using ht
  rw [← tendsto_nhds_unique hsm.hasSum.tendsto_sum_nat ht']
  exact hsm.hasSum

lemma tr_sum (s : ℂ) (N : ℕ) :
  ∑ n ∈ Finset.range N, tr s ((n : ℝ)+1) = (s-1) *
  ((∑ n ∈ Finset.range N, ep (-s) ((n : ℝ)+1)) + (ep (-s) ((N : ℝ)+1)-1)/2) + ep (1-s) ((N : ℝ)+1) - 1 := by
  induction N with
  | zero => simp [ep_one]
  | succ N ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; push_cast; unfold tr; ring

lemma regularized {s : ℂ} (hs : s ≠ 1) : (s-1) * riemannZeta s = riemannZeta₁ s := by
  rw [riemannZeta_eq_inv_sub_mul hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]

lemma tr_summable_norm (s : ℂ) (hs : 0 < s.re) : Summable fun n : ℕ => ‖tr s ((n : ℝ)+1)‖ := by
  exact (((B_hasSum s.re hs).summable.mul_left (1/8)).mul_left _).of_nonneg_of_le
    (fun _ => norm_nonneg _) (tr_bound s s.re le_rfl)

lemma tr_on_right (s : ℂ) (hs : 1 < s.re) :
    (s-1)/2 + 1 + (∑' n : ℕ, tr s ((n : ℝ)+1)) = riemannZeta₁ s := by
  have hz : HasSum (fun n : ℕ => ep (-s) ((n : ℝ)+1)) (riemannZeta s) := by
    have hn (n : ℕ) : ep (-s) ((n : ℝ)+1) = (↑n + 1 : ℂ) ^ (-s) := by rw [ep_cpow _ (by positivity)]; push_cast; rfl
    simp_rw [hn, Complex.cpow_neg, ← one_div]
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    apply Summable.hasSum
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
  have t := ((hz.tendsto_sum_nat.add ((ep_lim (-s) (by simp; linarith)).sub_const (1 : ℂ) |>.div_const 2)).const_mul (s-1)).add
    (ep_lim (1-s) (by simpa using sub_neg.mpr hs)) |>.sub_const (1 : ℂ)
  have hh := (tr_summable_norm s (by linarith)).of_norm.hasSum.tendsto_sum_nat
  simp_rw [tr_sum] at hh
  rw [tendsto_nhds_unique hh t, ← regularized (show s ≠ 1 by rintro rfl; norm_num at hs)]
  ring

lemma tr_diff : DifferentiableOn ℂ (fun s => ∑' n : ℕ, tr s ((n:ℝ)+1)) {s : ℂ | 0 < s.re} := by
  intro s hs
  change 0 < s.re at hs
  let V : Set ℂ := {w | s.re / 2 < w.re} ∩ {w | ‖w‖ < ‖s‖ + 1}
  have ho : IsOpen V := (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hv : s ∈ V := ⟨by change s.re / 2 < s.re; linarith, by change ‖s‖ < ‖s‖ + 1; linarith⟩
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableOn.differentiableAt _ (ho.mem_nhds hv)
  refine Complex.differentiableOn_tsum_of_summable_norm
    (((B_hasSum (s.re/2) (by linarith)).summable.mul_left (1/8)).mul_left ((‖s‖+2)^3))
    (fun n => (show Differentiable ℂ (fun w => tr w ((n:ℝ)+1)) by unfold tr ep; fun_prop).differentiableOn) ho ?_
  intro n w hw
  have hr : s.re/2 ≤ w.re := le_of_lt hw.1
  have hw' : ‖w‖ < ‖s‖ + 1 := hw.2
  have h0 : ‖w‖ ≤ ‖s‖+2 := by linarith
  have h1 : ‖w-1‖ ≤ ‖s‖+2 := by simpa using (norm_sub_le w (1:ℂ)).trans (by simpa using (show ‖w‖ + 1 ≤ ‖s‖ + 2 by linarith))
  have h2 : ‖w+1‖ ≤ ‖s‖+2 := by simpa using (norm_add_le w (1:ℂ)).trans (by simpa using (show ‖w‖ + 1 ≤ ‖s‖ + 2 by linarith))
  refine (tr_bound w _ hr n).trans ?_
  rw [show (‖s‖+2)^3 = (‖s‖+2)*((‖s‖+2)*(‖s‖+2)) by ring]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) (B_nonneg _ _))
  gcongr

lemma tr_identity (s : ℂ) (hs : 0 < s.re) :
    (s-1)/2 + 1 + (∑' n : ℕ, tr s ((n : ℝ)+1)) = riemannZeta₁ s := by
  let U : Set ℂ := {z | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hc : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have hd : DifferentiableOn ℂ (fun s => (s-1)/2 + 1 + (∑' n : ℕ, tr s ((n : ℝ)+1))) U :=
    (show Differentiable ℂ (fun s : ℂ => (s-1)/2+1) by fun_prop).differentiableOn.add tr_diff
  exact (hd.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd ho) hc.isPreconnected
    (by change (0:ℝ) < (2:ℂ).re; norm_num)
    (eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds
      (show (2:ℂ) ∈ {z : ℂ | 1 < z.re} by change (1:ℝ) < (2:ℂ).re; norm_num)) tr_on_right) hs

lemma half_est (s : ℂ) (hs : s.re = 1/2) :
    ‖riemannZeta s - (1/2 + (s-1)⁻¹)‖ ≤ ‖s‖ * ‖s+1‖ / 12 := by
  have hr : 0 < s.re := by linarith
  have hne : s ≠ 1 := by rintro rfl; norm_num at hs
  have h := tr_identity s hr
  rw [← regularized hne] at h
  have hsum : (∑' n : ℕ, tr s ((n:ℝ)+1)) = (s-1) * (riemannZeta s - (1/2 + (s-1)⁻¹)) := by
    have h' : (s-1) * (s-1)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hne)
    rw [mul_sub, mul_add, h', ← h]
    ring
  have hb := norm_tsum_le_tsum_norm (tr_summable_norm s hr)
  have hh := ((tr_summable_norm s hr).tsum_le_tsum (tr_bound s s.re le_rfl)
    (((B_hasSum s.re hr).summable.mul_left (1/8)).mul_left _))
  rw [tsum_mul_left, tsum_mul_left, (B_hasSum s.re hr).tsum_eq, hs] at hh
  rw [hsum, norm_mul] at hb
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  calc
    _ ≤ _ := hb.trans hh
    _ = _ := by ring

lemma crossing : ∃ s : ℂ, s.re = 1/2 ∧ ‖riemannZeta s‖ = 1 := by
  let p (t : ℝ) : ℂ := 1/2 + (t : ℂ) * I
  have hp (t : ℝ) : (p t).re = 1/2 := by norm_num [p, Complex.add_re, Complex.mul_re, Complex.div_re, Complex.normSq_apply]
  have hc : Continuous (fun t : ℝ => ‖riemannZeta (p t)‖) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hn : p t ≠ 1 := by intro h; have := hp t; rw [h, one_re] at this; norm_num at this
    exact ((differentiableAt_riemannZeta hn).continuousAt.comp (by unfold p; fun_prop)).norm
  have hlo : 1 ≤ ‖riemannZeta (p 0)‖ := by
    have h := half_est (p 0) (hp 0)
    have he0 : p 0 = ((1/2 : ℝ) : ℂ) := by simp [p]
    have he1 : (1/2 + (p 0 - 1)⁻¹ : ℂ) = ((-3/2 : ℝ) : ℂ) := by rw [he0]; push_cast; norm_num
    have he2 : p 0 + 1 = ((3/2 : ℝ) : ℂ) := by rw [he0]; push_cast; ring
    have hh := norm_sub_norm_le (1/2 + (p 0 - 1)⁻¹) (riemannZeta (p 0))
    rw [norm_sub_rev] at hh
    rw [he2, he1, he0] at h
    rw [he1] at hh
    rw [he0] at hh ⊢
    norm_num at h hh ⊢
    linarith
  have hhi : ‖riemannZeta (p 1)‖ ≤ 1 := by
    have h := half_est (p 1) (hp 1)
    have h1 : ‖p 1‖ ≤ 9/8 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 9/8), Complex.sq_norm]
      norm_num [p, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im]
    have h2 : ‖p 1 + 1‖ ≤ 11/6 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 11/6), Complex.sq_norm]
      norm_num [p, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im]
    have h3 : ‖(1/2 + (p 1 - 1)⁻¹ : ℂ)‖ ≤ 13/16 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 13/16), Complex.sq_norm]
      norm_num [p, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im]
    have hh := norm_sub_norm_le (riemannZeta (p 1)) (1/2 + (p 1 - 1)⁻¹)
    have hm := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 9/8)
    linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn ⟨hhi,hlo⟩
  exact ⟨p t, hp t, ht⟩

end OMA.Mo114714

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114714.main) := by
  intro h
  obtain ⟨s, hr, hn⟩ := OMA.Mo114714.crossing
  have hs : 1 - s = starRingEnd ℂ s := by
    apply Complex.ext <;> simp [hr] <;> norm_num
  have hz : riemannZeta s ≠ 0 := by
    intro hz
    simp [hz] at hn
  have hc : (starRingEnd ℂ) (riemannZeta s) ≠ 0 := by simpa using hz
  have hp : riemannZeta s * (starRingEnd ℂ) (riemannZeta s) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hn]
    norm_num
  have he : 1 / (starRingEnd ℂ) (riemannZeta s) = riemannZeta s := (div_eq_iff hc).mpr hp.symm
  apply h.2.2 s (by rw [hr]; constructor <;> norm_num) (by rwa [hs, riemannZeta_conj]) _ hr
  rw [hs, riemannZeta_conj, he, ← two_mul, norm_mul, hn]
  norm_num
