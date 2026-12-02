import OMAStatements.S_mo_103541

open MeasureTheory Set OMA.S_mo_103541
open scoped ENNReal BigOperators ContDiff

namespace OMA.Heat

abbrev dyad (j : ℕ) := Finset.Ico (2^j : ℕ) (2^(j+1))
abbrev R (j : ℕ) : ℝ := 2^j

lemma radiusPos (j : ℕ) : 0 < R j := by unfold R; positivity
lemma radiusOne (j : ℕ) : 1 ≤ R j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

lemma radiusBounds {j n : ℕ} (hn : n ∈ dyad j) : R j ≤ (n:ℝ) ∧ (n:ℝ) < 2 * R j := by
  obtain ⟨h, h'⟩ := Finset.mem_Ico.mp hn
  unfold R
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [pow_succ'] at h'
  exact_mod_cast h'

lemma energyNonneg (a : ℤ → ℂ) (j : ℕ) : 0 ≤ bandEnergy j a := by
  unfold bandEnergy
  exact Finset.sum_nonneg fun _ _ => by positivity

lemma modeAC {T : ℝ} {v : ℝ → ℂ} (h : AbsolutelyContinuousOnInterval v 0 T) :
    AbsolutelyContinuousOnInterval (fun t => ‖v t‖ ^ 2) 0 T := by
  have hn : AbsolutelyContinuousOnInterval (fun t => ‖v t‖) 0 T := by
    rw [absolutelyContinuousOnInterval_iff] at h ⊢
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := h ε hε
    refine ⟨δ, hδ, fun E hE hlen => lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) (h E hE hlen)⟩
    rw [Real.dist_eq, dist_eq_norm]
    exact abs_norm_sub_norm_le _ _
  simpa only [pow_two] using hn.fun_mul hn

lemma modeD {v : ℝ → ℂ} {x : ℝ} {z : ℂ} (h : HasDerivAt v z x) :
    HasDerivAt (fun t => ‖v t‖ ^ 2) (2 * ((v x).re * z.re + (v x).im * z.im)) x := by
  have hr : HasDerivAt (fun t => (v t).re) z.re x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  have hi : HasDerivAt (fun t => (v t).im) z.im x := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
  have hh := (hr.pow 2).add (hi.pow 2)
  have hf : (fun t => ‖v t‖ ^ 2) = (fun t => (v t).re) ^ 2 + (fun t => (v t).im) ^ 2 := by
    funext t
    rw [Complex.sq_norm, Complex.normSq_apply]
    change _ = (v t).re ^ 2 + (v t).im ^ 2
    ring
  have hd : 2 * ((v x).re * z.re + (v x).im * z.im) =
      (2:ℝ) * (v x).re ^ (2-1:ℕ) * z.re + (2:ℝ) * (v x).im ^ (2-1:ℕ) * z.im := by norm_num; ring
  rw [hf, hd]
  exact hh

lemma modeI (a b : ℂ) (k : ℤ) (L : ℝ) (hL : 0 < L) (hk : L ≤ (k : ℝ)^2) :
    2 * (a.re * (-((k : ℂ)^2) * a + b).re + a.im * (-((k : ℂ)^2) * a + b).im) + L * ‖a‖^2 ≤ ‖b‖^2 / L := by
  have hh : 0 ≤ ((k : ℝ)^2 - L) * (a.re^2 + a.im^2) := mul_nonneg (sub_nonneg.mpr hk) (by positivity)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, le_div_iff₀ hL]
  rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith [sq_nonneg (L*a.re-b.re), sq_nonneg (L*a.im-b.im), mul_nonneg hL.le hh]

lemma fromModes {T : ℝ} {u f : ℝ → ℤ → ℂ} (h : FourierHeatEquation T u f) : BandEnergyInequalities T u f := by
  refine ⟨⟨(h 0).1, ?_⟩, ?_⟩
  · simpa using (h 0).2
  intro j
  let S := dyad j
  refine ⟨?_, ?_⟩
  · change AbsolutelyContinuousOnInterval (fun t => ∑ n ∈ S, (‖u t (n : ℤ)‖^2 + ‖u t (-(n : ℤ))‖^2)) 0 T
    induction S using Finset.induction_on with
    | empty =>
      simpa using (contDiffOn_const (c := (0 : ℝ)) (n := 1) (𝕜 := ℝ)).absolutelyContinuousOnInterval (a := 0) (b := T)
    | insert n S hn ih =>
      simp only [Finset.sum_insert hn]
      exact ((modeAC (h n).1).fun_add (modeAC (h (-(n : ℤ))).1)).fun_add ih
  · have hh := ae_all_iff.mpr (fun k => (h k).2)
    filter_upwards [hh] with t ht
    let D := fun k : ℤ => 2 * ((u t k).re * (-((k : ℂ)^2) * u t k + f t k).re +
      (u t k).im * (-((k : ℂ)^2) * u t k + f t k).im)
    refine ⟨∑ n ∈ S, (D n + D (-(n : ℤ))), ?_, ?_⟩
    · exact HasDerivAt.fun_sum (fun n _ => (modeD (ht n)).add (modeD (ht (-(n : ℤ)))))
    · change (∑ n ∈ S, (D n + D (-(n : ℤ)))) + _ * (∑ n ∈ S, _) ≤ (∑ n ∈ S, _) / _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_le_sum
      intro n hn
      have hbase : (2:ℝ)^j ≤ n := (radiusBounds hn).1
      have hs : ((2:ℝ)^j)^2 ≤ (n:ℝ)^2 := by gcongr
      have hp : 0 < ((2:ℝ)^j)^2 := by positivity
      have h1 : D n + _ * ‖u t (n : ℤ)‖^2 ≤ _ := modeI (u t n) (f t n) n _ hp (by exact_mod_cast hs)
      have h2 : D (-(n:ℤ)) + _ * ‖u t (-(n : ℤ))‖^2 ≤ _ := modeI (u t (-(n:ℤ))) (f t (-(n:ℤ))) (-(n:ℤ)) _ hp (by push_cast; simpa using hs)
      rw [add_div, mul_add]
      linarith only [h1, h2]

lemma odeBound {T L M : ℝ} (hT : 0 < T) (hL : 0 < L) {v : ℝ → ℝ}
    (h : AbsolutelyContinuousOnInterval v 0 T)
    (hd : ∀ᵐ t ∂timeMeasure T, ∃ d, HasDerivAt v d t ∧ d + L * v t ≤ M)
    (h0 : 0 ≤ v 0) (hM : 0 ≤ M) :
    ∀ t ∈ Icc 0 T, v t ≤ v 0 + M / L := by
  let w := fun x => Real.exp (L*x) * (v x - M/L)
  have hw : AbsolutelyContinuousOnInterval w 0 T := by
    have he : ContDiff ℝ 1 (fun x : ℝ => Real.exp (L*x)) := by fun_prop
    have hc : ContDiff ℝ 1 (fun _ : ℝ => M / L) := contDiff_const
    exact he.contDiffOn.absolutelyContinuousOnInterval.fun_mul
      (h.fun_sub hc.contDiffOn.absolutelyContinuousOnInterval)
  have hdw : ∀ᵐ x ∂timeMeasure T, deriv w x ≤ 0 := by
    filter_upwards [hd] with x hx
    obtain ⟨d, hd, hineq⟩ := hx
    have hh : HasDerivAt w _ x := (((hasDerivAt_id x).const_mul L).exp).mul (hd.sub_const (M/L))
    have hm : L * (M/L) = M := by field_simp
    rw [hh.deriv]
    change Real.exp (L*x) * (L * 1) * (v x - M/L) + Real.exp (L*x) * d ≤ 0
    have hi : L * (v x - M/L) + d ≤ 0 := by rw [mul_sub, hm]; linarith
    simpa only [mul_add, mul_assoc, mul_one] using mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (L*x)).le hi
  intro t ht
  have hw' : AbsolutelyContinuousOnInterval w 0 t := hw.mono (by
    rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
    exact Icc_subset_Icc le_rfl ht.2)
  have hae : ∀ᵐ x ∂volume.restrict (Ioc 0 t), deriv w x ≤ 0 := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl) hdw
  have hwt : w t ≤ w 0 := by
    rw [← sub_nonpos, ← hw'.integral_deriv_eq_sub, intervalIntegral.integral_of_le ht.1]
    exact integral_nonpos_of_ae hae
  have he : 1 ≤ Real.exp (L*t) := Real.one_le_exp (mul_nonneg hL.le ht.1)
  change Real.exp (L*t) * (v t - M/L) ≤ Real.exp (L*0) * (v 0 - M/L) at hwt
  simp only [mul_zero, Real.exp_zero, one_mul] at hwt
  by_contra! hb
  have hn : 0 ≤ v t - M/L := by linarith
  have hm : v t - M/L ≤ Real.exp (L*t) * (v t - M/L) := by nlinarith [mul_nonneg (sub_nonneg.mpr he) hn]
  linarith [div_nonneg hM hL.le]

lemma coeffUnif {v : ℝ → ℂ} (hv : Continuous v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖fourierCoeffOn Real.two_pi_pos v k‖ ≤ C := by
  have hc : ContinuousOn (fun x => ‖v x‖) (Icc 0 (2 * Real.pi)) := hv.norm.continuousOn
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr Real.two_pi_pos.le) hc
  refine ⟨‖v x‖, norm_nonneg _, fun k => ?_⟩
  rw [fourierCoeffOn_eq_integral, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr Real.two_pi_pos)]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
    (f := fun y => fourier (-k) (y : AddCircle (2 * Real.pi)) • v y) (C := ‖v x‖) (by
      intro y hy
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
      apply hmax
      simpa only [uIcc_of_le Real.two_pi_pos.le] using uIoc_subset_uIcc hy)
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hh
  calc
    _ ≤ (1 / (2 * Real.pi)) * (‖v x‖ * (2 * Real.pi)) := by gcongr
    _ = _ := by field_simp

lemma coeffStep {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) (hper : Function.Periodic v (2 * Real.pi)) (k : ℤ) (hk : k ≠ 0) :
    ‖fourierCoeffOn Real.two_pi_pos v k‖ * |(k : ℝ)| =
    ‖fourierCoeffOn Real.two_pi_pos (deriv v) k‖ := by
  have hd : Differentiable ℝ v := hv.differentiable (by simp)
  have hdc : Continuous (deriv v) := (contDiff_infty_iff_deriv.mp hv).2.continuous
  have hb : v (2 * Real.pi) = v 0 := by simpa using hper 0
  rw [fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hk (fun x _ => (hd x).hasDerivAt)
    (hdc.intervalIntegrable 0 _), hb, sub_self, mul_zero, zero_sub]
  simp only [Complex.ofReal_zero, sub_zero, norm_neg, norm_mul, norm_div, norm_one, Complex.norm_I, mul_one, Complex.norm_intCast,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat, abs_of_pos Real.pi_pos]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  field_simp [abs_ne_zero.mpr hk', Real.pi_ne_zero]
  norm_num

lemma derivPeriodic {v : ℝ → ℂ} {P : ℝ} (hv : Differentiable ℝ v) (hp : Function.Periodic v P) : Function.Periodic (deriv v) P := by
  intro x
  have h0 : HasDerivAt (fun y : ℝ => y + P) 1 x := (hasDerivAt_id x).add_const P
  have h := (hv (x + P)).hasDerivAt.scomp x h0
  have he : v ∘ (fun y => y + P) = v := funext hp
  rw [he, one_smul] at h
  exact h.deriv.symm

lemma initialDecay (g : AddCircle (2 * Real.pi) → ℝ)
    (hg : ContDiff ℝ ∞ (fun x : ℝ => g (x : AddCircle (2 * Real.pi)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, k ≠ 0 → ‖initialMode g k‖ * |(k : ℝ)|^3 ≤ C := by
  let v := fun x : ℝ => (g (x : AddCircle (2 * Real.pi)) : ℂ)
  have hv : ContDiff ℝ ∞ v := Complex.ofRealCLM.contDiff.comp hg
  have hp : Function.Periodic v (2 * Real.pi) := by
    intro x
    change (g ((x + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) : ℂ) = _
    rw [AddCircle.coe_add_period]
  have h1 := (contDiff_infty_iff_deriv.mp hv).2
  have h2 := (contDiff_infty_iff_deriv.mp h1).2
  have h3 := (contDiff_infty_iff_deriv.mp h2).2
  obtain ⟨C, hC, hbd⟩ := coeffUnif h3.continuous
  refine ⟨C, hC, fun k hk => ?_⟩
  let : Fact (0 < (2:ℝ) * Real.pi) := ⟨Real.two_pi_pos⟩
  have hEq : initialMode g k = fourierCoeffOn Real.two_pi_pos v k := by
    rw [initialMode, fourierCoeff_eq_intervalIntegral _ _ 0, fourierCoeffOn_eq_integral]
    simp [v]
  have hp1 := derivPeriodic (hv.differentiable (by simp)) hp
  have hp2 := derivPeriodic (h1.differentiable (by simp)) hp1
  rw [hEq, pow_succ, pow_succ, pow_one, ← mul_assoc, ← mul_assoc, coeffStep hv hp k hk,
    coeffStep h1 hp1 k hk, coeffStep h2 hp2 k hk]
  exact hbd k

lemma initialScaled {a : ℤ → ℂ} {C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ k : ℤ, k ≠ 0 → ‖a k‖ * |(k:ℝ)|^3 ≤ C) (j : ℕ) :
    (R j)^4 * bandEnergy j a ≤ 2*C^2 * ((1/2 : ℝ)^j) := by
  let r := R j
  have hr : 0 < r := radiusPos j
  have hcard : ((dyad j).card : ℝ) = r := by
    have hnat : (dyad j).card = 2^j := by rw [Nat.card_Ico, pow_succ']; omega
    change ((dyad j).card : ℝ) = (2:ℝ)^j
    exact_mod_cast hnat
  have hb : bandEnergy j a ≤ r * (2*C^2/r^6) := by
    calc
      _ ≤ ∑ _ ∈ dyad j, (2*C^2/r^6) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' := (radiusBounds hn).1
        have hp : 0 < (n:ℝ) := hr.trans_le hn'
        have hk : (n:ℤ) ≠ 0 := by exact_mod_cast hp.ne'
        have hterm (k : ℤ) (hk : k ≠ 0) (hkn : |(k:ℝ)| = n) : ‖a k‖^2 ≤ C^2/r^6 := by
          have h1 : r^3 ≤ |(k:ℝ)|^3 := by rw [hkn]; gcongr
          have h2 : ‖a k‖ * r^3 ≤ C := (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans (h k hk)
          have h3 : (‖a k‖ * r^3)^2 ≤ C^2 := by gcongr
          apply (le_div_iff₀ (by positivity)).2
          simpa only [mul_pow, ← pow_mul] using h3
        have h1 := hterm n hk (by push_cast; exact abs_of_nonneg hp.le)
        have h2 := hterm (-(n:ℤ)) (neg_ne_zero.mpr hk) (by push_cast; rw [abs_neg, abs_of_nonneg hp.le])
        exact (add_le_add h1 h2).trans_eq (by rw [← add_div]; ring)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  change r^4 * bandEnergy j a ≤ _
  calc
    _ ≤ r^4 * (r * (2*C^2/r^6)) := by gcongr
    _ = 2*C^2 * ((1/2:ℝ)^j) := by
      rw [one_div, inv_pow, ← show r = (2:ℝ)^j from rfl]
      field_simp

lemma dyadPos {j n : ℕ} (h : n ∈ dyad j) : 0 < n :=
  lt_of_lt_of_le (by positivity) (Finset.mem_Ico.mp h).1

noncomputable def dyadEquiv : (Σ j : ℕ, ↥(dyad j)) ≃ ℕ := by
  refine Equiv.ofBijective (fun z => z.2.val - 1) ⟨?_, ?_⟩
  · rintro ⟨i, a, ha⟩ ⟨j, b, hb⟩ hab
    have h : a = b := by
      have h1 := dyadPos ha
      have h2 := dyadPos hb
      change a - 1 = b - 1 at hab
      omega
    subst b
    have hlog (k : ℕ) (hk : a ∈ dyad k) : Nat.log 2 a = k :=
      Nat.log_eq_of_pow_le_of_lt_pow (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
    have hij := (hlog i ha).symm.trans (hlog j hb)
    subst j
    rfl
  · intro n
    have h : n + 1 ∈ dyad (Nat.log 2 (n + 1)) := Finset.mem_Ico.mpr
      ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) _⟩
    exact ⟨⟨_, ⟨_, h⟩⟩, by simp⟩

lemma natSplit (b : ℕ → ℝ≥0∞) : ∑' n, b n = b 0 + ∑' n, b (n+1) := by
  rw [← Equiv.natEquivNatSumPUnit.symm.tsum_eq b, Summable.tsum_sum ENNReal.summable ENNReal.summable]
  change (∑' n, b (n+1)) + (∑' _ : PUnit.{1}, b 0) = _
  rw [tsum_fintype (L := .unconditional PUnit.{1})]
  simp [add_comm]

lemma dyadPartition (b : ℤ → ℝ≥0∞) :
    ∑' k, b k = b 0 + ∑' j : ℕ, ∑ n ∈ dyad j, (b (n:ℤ) + b (-(n:ℤ))) := by
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq b, Summable.tsum_sum ENNReal.summable ENNReal.summable]
  change (∑' n : ℕ, b (n:ℤ)) + (∑' n : ℕ, b (-(↑(n+1):ℤ))) = _
  rw [natSplit (fun n : ℕ => b (n:ℤ))]
  simp only [Int.natCast_zero, add_assoc, ← ENNReal.tsum_add]
  congr 1
  rw [← dyadEquiv.tsum_eq (fun n : ℕ => b (↑(n+1):ℤ) + b (-(↑(n+1):ℤ))), ENNReal.tsum_sigma']
  congr 1
  funext j
  rw [tsum_fintype]
  calc
    _ = ∑ n : ↥(dyad j), (b (n.val:ℤ) + b (-(n.val:ℤ))) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hp := dyadPos n.property
      have hn' : dyadEquiv ⟨j, n⟩ + 1 = n.val := by
        change n.val - 1 + 1 = n.val
        omega
      rw [hn']
    _ = _ := Finset.sum_coe_sort (dyad j) (fun n : ℕ => b (n:ℤ) + b (-(n:ℤ)))

noncomputable abbrev weight (s : ℝ) (k : ℤ) : ℝ := (1+(k:ℝ)^2)^s

lemma highWeight {j n : ℕ} (hn : n ∈ dyad j) : (1 + (n:ℝ)^2)^2 ≤ 25 * (R j)^4 := by
  have hh : (n:ℝ)^2 ≤ (2*R j)^2 := by gcongr; exact (radiusBounds hn).2.le
  have hh' : 1 ≤ (R j)^2 := by nlinarith [radiusOne j]
  have hi : 1 + (n:ℝ)^2 ≤ 5 * (R j)^2 := by nlinarith
  calc
    _ ≤ (5 * (R j)^2)^2 := by gcongr
    _ = _ := by ring

lemma lowWeight {s : ℝ} (hs : 0 < s) {j n : ℕ} (hn : n ∈ dyad j) :
    ((2:ℝ)^s)^j ≤ (1 + (n:ℝ)^2)^s := by
  have h : ((2:ℝ)^s)^j = (R j)^s := by
    rw [← Real.rpow_natCast ((2:ℝ)^s) j, ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),
      mul_comm s (j:ℝ), Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)), Real.rpow_natCast]
  rw [h]
  apply Real.rpow_le_rpow (by positivity) _ hs.le
  have hn' := (radiusBounds hn).1
  nlinarith [sq_nonneg ((n:ℝ) - 1/2)]

lemma forceScaled {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) (a : ℤ → ℂ)
    (ha : sobolevNormSq s a ≤ ENNReal.ofReal M) (j : ℕ) :
    bandEnergy j a ≤ M * (((2:ℝ)^s)⁻¹)^j := by
  have hp : 0 < ((2:ℝ)^s)^j := by positivity
  let b := fun k : ℤ => ENNReal.ofReal (weight s k * ‖a k‖^2)
  have hband : (∑ n ∈ dyad j, (b n + b (-(n:ℤ)))) ≤ ENNReal.ofReal M := by
    change (∑' k, b k) ≤ ENNReal.ofReal M at ha
    rw [dyadPartition] at ha
    exact (ENNReal.le_tsum j).trans (le_add_self.trans ha)
  have hb : ENNReal.ofReal (((2:ℝ)^s)^j * bandEnergy j a) ≤ ENNReal.ofReal M := by
    refine le_trans ?_ hband
    unfold bandEnergy
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
    apply Finset.sum_le_sum
    intro n hn
    rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    have hw := lowWeight hs hn
    have hw1 : ((2:ℝ)^s)^j ≤ weight s (n:ℤ) := by simpa [weight] using hw
    have hw2 : ((2:ℝ)^s)^j ≤ weight s (-(n:ℤ)) := by simpa [weight] using hw
    exact add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hw1 (sq_nonneg _)))
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hw2 (sq_nonneg _)))
  have hle := (ENNReal.ofReal_le_ofReal_iff hM).1 hb
  rw [inv_pow, ← div_eq_mul_inv]
  exact (le_div_iff₀ hp).2 (by simpa only [mul_comm] using hle)

lemma upperBand (a : ℤ → ℂ) (j : ℕ) :
    (∑ n ∈ dyad j, (ENNReal.ofReal (weight 2 n * ‖a (n:ℤ)‖^2) +
      ENNReal.ofReal (weight 2 (-(n:ℤ)) * ‖a (-(n:ℤ))‖^2))) ≤
      ENNReal.ofReal (25 * ((R j)^4 * bandEnergy j a)) := by
  rw [← mul_assoc, bandEnergy, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
  apply Finset.sum_le_sum
  intro n hn
  rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
  have hw := highWeight hn
  have hr (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := Real.rpow_two x
  have hw1 : weight 2 (n:ℤ) ≤ 25*(R j)^4 := by simpa [weight, hr] using hw
  have hw2 : weight 2 (-(n:ℤ)) ≤ 25*(R j)^4 := by simpa [weight, hr] using hw
  exact add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hw1 (sq_nonneg _)))
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hw2 (sq_nonneg _)))

lemma geomFinite {p q A B : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hq : 0 ≤ q) (hq' : q < 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∑' j : ℕ, ENNReal.ofReal (25 * (A * p^j + B * q^j))) < ⊤ := by
  have h (j : ℕ) : ENNReal.ofReal (25 * (A * p^j + B * q^j)) =
      ENNReal.ofReal 25 * (ENNReal.ofReal A * (ENNReal.ofReal p)^j + ENNReal.ofReal B * (ENNReal.ofReal q)^j) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hB, ENNReal.ofReal_pow hp, ENNReal.ofReal_pow hq]
  simp only [h, ENNReal.tsum_mul_left, ENNReal.tsum_add]
  have hpp : ENNReal.ofReal p < 1 := by simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).2 hp'
  have hqq : ENNReal.ofReal q < 1 := by simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).2 hq'
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_geometric_lt_top.2 hpp),
     ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_geometric_lt_top.2 hqq)⟩)

lemma fromBands {T s : ℝ} (hT : 0 < T) (hs : 0 < s) {u f : ℝ → ℤ → ℂ}
    (hf : essSup (fun t => sobolevNormSq s (f t)) (timeMeasure T) < ⊤)
    {C : ℝ} (hC : 0 ≤ C) (hi : ∀ k : ℤ, k ≠ 0 → ‖u 0 k‖ * |(k:ℝ)|^3 ≤ C)
    (h : BandEnergyInequalities T u f) : essSup (fun t => sobolevNormSq 2 (u t)) (timeMeasure T) < ⊤ := by
  let M := (essSup (fun t => sobolevNormSq s (f t)) (timeMeasure T)).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hf' : ∀ᵐ t ∂timeMeasure T, sobolevNormSq s (f t) ≤ ENNReal.ofReal M := by
    rw [show ENNReal.ofReal M = _ from ENNReal.ofReal_toReal hf.ne]
    exact ENNReal.ae_le_essSup _
  let q := ((2:ℝ)^s)⁻¹
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : q < 1 := by
    have hh : 1 < (2:ℝ)^s := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hs
    exact inv_lt_one_of_one_lt₀ hh
  have hall (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (R j)^4 * bandEnergy j (u t) ≤ 2*C^2*(1/2:ℝ)^j + M*q^j := by
    let L := (R j)^2
    have hL : 0 < L := by dsimp [L, R]; positivity
    have hd : ∀ᵐ t ∂timeMeasure T, ∃ d, HasDerivAt (fun r => bandEnergy j (u r)) d t ∧
        d + L * bandEnergy j (u t) ≤ M*q^j/L := by
      filter_upwards [(h.2 j).2, hf'] with x hx hb
      obtain ⟨d, hd, hd'⟩ := hx
      exact ⟨d, hd, hd'.trans (div_le_div_of_nonneg_right (forceScaled hs hM (f x) hb j) hL.le)⟩
    have hh := odeBound hT hL (h.2 j).1 hd (energyNonneg (u 0) j) (by positivity) t ht
    calc
      _ ≤ (R j)^4 * (bandEnergy j (u 0) + (M*q^j/L)/L) := by gcongr
      _ = (R j)^4 * bandEnergy j (u 0) + M*q^j := by
        rw [mul_add]
        congr 1
        dsimp [L]
        field_simp
      _ ≤ _ := add_le_add (initialScaled hC hi j) le_rfl
  obtain ⟨D, hD⟩ := h.1.1.exists_bound
  rw [uIcc_of_le hT.le] at hD
  let K : ℝ≥0∞ := ENNReal.ofReal (D^2) + ∑' j : ℕ, ENNReal.ofReal (25 * (2*C^2*(1/2:ℝ)^j + M*q^j))
  have hK : K < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
    geomFinite (by norm_num) (by norm_num) hq hq' (by positivity) hM⟩
  refine lt_of_le_of_lt (essSup_le_of_ae_le K ?_) hK
  have ha : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T := ae_restrict_mem measurableSet_Ioo
  filter_upwards [ha] with t ht
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
  change (∑' k : ℤ, ENNReal.ofReal (weight 2 k * ‖u t k‖^2)) ≤ K
  rw [dyadPartition]
  apply add_le_add
  · simp only [weight, Int.cast_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, Real.one_rpow, one_mul]
    exact ENNReal.ofReal_le_ofReal (by gcongr; exact hD t ht')
  · apply ENNReal.tsum_le_tsum
    intro j
    exact (upperBand (u t) j).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hall j t ht') (by norm_num)))

end OMA.Heat

theorem OMA.solution : type_of% @OMA.S_mo_103541.main := by
  intro T hT g u f hg hu _ _ _ hf
  refine ⟨OMA.Heat.fromModes, ?_⟩
  intro h
  obtain ⟨s, hs, hf⟩ := hf
  obtain ⟨C, hC, hi⟩ := OMA.Heat.initialDecay g hg
  apply OMA.Heat.fromBands hT hs hf hC _ h
  intro k hk
  rw [hu]
  exact hi k hk
