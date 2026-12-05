import OMAStatements.S_mo_205906

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.MO205906

noncomputable def weight (p c t : ℝ) : ℝ := t ^ (p - 1) * Real.exp (-t - c / t)
noncomputable def kernel (p z c t : ℝ) : ℝ := Real.sqrt (1 - z / t) * weight p c t

lemma weight_measurable (p c : ℝ) : Measurable (weight p c) := by
  unfold weight
  fun_prop

lemma kernel_measurable (p z c : ℝ) : Measurable (kernel p z c) := by
  unfold kernel weight
  fun_prop

lemma weight_nonneg (p c : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ weight p c t := by
  unfold weight
  positivity

lemma weight_integrable {p z c : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (hc : 0 < z ∨ 0 ≤ c) :
    IntegrableOn (weight p c) (Ioi z) := by
  have H : IntegrableOn (fun t : ℝ => t ^ (p - 1) * Real.exp (-t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using (integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := p - 1) (by linarith) zero_lt_one)
  have H' : IntegrableOn (fun t : ℝ => t ^ (p - 1) * Real.exp (-t)) (Ioi z) :=
    H.mono_set (fun _ ht => hz.trans_lt ht)
  refine (H'.const_mul (Real.exp (|c| / z))).mono' (weight_measurable p c).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change z < t at ht
  have ht0 : 0 < t := hz.trans_lt ht
  have Hc : -c / t ≤ |c| / z := by
    rcases hc with hz' | hc'
    · calc
        -c / t ≤ |c| / t := div_le_div_of_nonneg_right (neg_le_abs c) ht0.le
        _ ≤ |c| / z := div_le_div_of_nonneg_left (abs_nonneg c) hz' ht.le
    · exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc') ht0.le).trans (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ _ ht0.le)]
  change t ^ (p - 1) * Real.exp (-t - c / t) ≤ Real.exp (|c| / z) * (t ^ (p - 1) * Real.exp (-t))
  rw [mul_left_comm, ← Real.exp_add]
  gcongr
  linarith [show -c / t = -(c / t) by ring]

lemma kernel_integrable {p z c : ℝ} (hz : 0 ≤ z) (hw : IntegrableOn (weight p c) (Ioi z)) :
    IntegrableOn (kernel p z c) (Ioi z) := by
  refine hw.mono' (kernel_measurable p z c).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := hz.trans_lt ht
  have hw' := weight_nonneg p c ht0.le
  have hs : Real.sqrt (1 - z / t) ≤ 1 := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    linarith [div_nonneg hz ht0.le]
  rw [Real.norm_eq_abs, kernel, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hw')]
  simpa using mul_le_mul_of_nonneg_right hs hw'

lemma kernel_diverge {c : ℝ} (hc : c < 0) : ¬ IntegrableOn (kernel 1 0 c) (Ioi 0) := by
  intro H
  have H' := (H.mono_set (show Ioo (0 : ℝ) 1 ⊆ Ioi 0 from fun _ ht => ht.1)).const_mul ((Real.exp (-1) * -c)⁻¹)
  have HH : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioo 0 1) := by
    refine H'.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have hK : 0 < Real.exp (-1) * -c := mul_pos (Real.exp_pos _) (neg_pos.mpr hc)
    rw [Real.rpow_neg_one, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht0.le)]
    change t⁻¹ ≤ (Real.exp (-1) * -c)⁻¹ * kernel 1 0 c t
    rw [← div_eq_inv_mul, le_div_iff₀ hK]
    simp only [kernel, weight, zero_div, sub_zero, Real.sqrt_one, one_mul, sub_self, Real.rpow_zero, Real.exp_sub]
    have ht1 : Real.exp (-1) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
    rw [div_eq_mul_inv, ← Real.exp_neg]
    calc
      t⁻¹ * (Real.exp (-1) * -c) = Real.exp (-1) * (-c / t) := by ring
      _ ≤ Real.exp (-t) * Real.exp (-(c / t)) := by
        have hh := Real.add_one_le_exp (-(c / t))
        exact mul_le_mul ht1 (by linarith only [hh, show -c / t = -(c / t) by ring])
          (div_nonneg (neg_nonneg.mpr hc.le) ht0.le) (Real.exp_pos _).le
  exact (lt_irrefl _) ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp HH)

lemma choose_half_sign {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    Ring.choose (1 / 2 : ℝ) (n + 1) * (-u) ^ (n + 1) ≤ 0 := by
  induction n with
  | zero => simpa [Ring.choose_one_right] using (mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 1 / 2 by norm_num) (neg_nonpos.mpr hu))
  | succ n ih =>
    have H := Ring.choose_smul_choose (1 / 2 : ℝ) (Nat.le_succ (n + 1))
    have hsub : (n + 1).succ - (n + 1) = 1 := by omega
    simp only [Nat.choose_succ_self_right, nsmul_eq_mul, hsub, Ring.choose_one_right] at H
    have hh : 0 ≤ ((n + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have he : ((n + 2 : ℕ) : ℝ) * (Ring.choose (1 / 2 : ℝ) (n + 2) * (-u) ^ (n + 2)) =
        (Ring.choose (1 / 2 : ℝ) (n + 1) * (-u) ^ (n + 1)) * ((((n + 1 : ℕ) : ℝ) - 1 / 2) * u) := by
      rw [← mul_assoc, H, pow_succ (-u) (n + 1)]
      ring
    exact nonpos_of_mul_nonpos_right (by rw [he]; exact mul_nonpos_of_nonpos_of_nonneg ih (mul_nonneg hh hu)) (by positivity)

lemma binom_half {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    HasSum (fun n => Ring.choose (1 / 2 : ℝ) n * (-u) ^ n) (Real.sqrt (1 - u)) := by
  have h : -u ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
    rwa [Real.norm_eq_abs, abs_neg, abs_of_nonneg hu]
  simpa [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, Real.sqrt_eq_rpow, sub_eq_add_neg, mul_comm] using
    (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := 1 / 2)).hasSum h

lemma binom_half_norm {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    HasSum (fun n => ‖Ring.choose (1 / 2 : ℝ) n * (-u) ^ n‖) (2 - Real.sqrt (1 - u)) := by
  let f : ℕ → ℝ := fun n => Ring.choose (1 / 2 : ℝ) n * (-u) ^ n
  have h0 : f 0 = 1 := by simp [f]
  have H : HasSum (fun n => f (n + 1)) (Real.sqrt (1 - u) - 1) := by
    apply (hasSum_nat_add_iff (f := f) 1).2
    rw [Finset.sum_range_one, h0, sub_add_cancel]
    exact binom_half hu hu'
  have H' : HasSum (fun n => ‖f (n + 1)‖) (1 - Real.sqrt (1 - u)) := by
    simp_rw [show ∀ n, ‖f (n + 1)‖ = -f (n + 1) from fun n => Real.norm_of_nonpos (choose_half_sign hu n)]
    rw [← neg_sub]
    exact H.neg
  have J := (hasSum_nat_add_iff (f := fun n => ‖f n‖) 1).mp H'
  rw [Finset.sum_range_one, h0, norm_one, show 1 - Real.sqrt (1 - u) + 1 = 2 - Real.sqrt (1 - u) by ring] at J
  exact J

lemma series {p z c : ℝ} (hz : 0 < z) (hw : IntegrableOn (weight p c) (Ioi z)) :
    HasSum (fun n : ℕ => Ring.choose (1 / 2 : ℝ) n * (-z) ^ n * S_mo_205906.generalizedUpperGamma (p - n) z c)
      (∫ t in Ioi z, kernel p z c t) := by
  let F : ℕ → ℝ → ℝ := fun n t => Ring.choose (1 / 2 : ℝ) n * (-(z / t)) ^ n * weight p c t
  let μ := volume.restrict (Ioi z)
  have hh : ∀ t ∈ Ioi z, 0 ≤ z / t ∧ z / t < 1 ∧ 0 ≤ weight p c t := by
    intro t ht
    have ht0 : 0 < t := hz.trans ht
    exact ⟨div_nonneg hz.le ht0.le, (div_lt_one ht0).2 ht, weight_nonneg _ _ ht0.le⟩
  have hnorm : ∀ t ∈ Ioi z, HasSum (fun n => ‖F n t‖) ((2 - Real.sqrt (1 - z / t)) * weight p c t) := by
    intro t ht
    obtain ⟨h₀, h₁, h₂⟩ := hh t ht
    simpa only [F, norm_mul, Real.norm_of_nonneg h₂] using (binom_half_norm h₀ h₁).mul_right (weight p c t)
  have hmeas : ∀ n, Measurable (F n) := by intro n; dsimp [F, weight]; fun_prop
  have hbd : Integrable (fun t => ∑' n, ‖F n t‖) μ := by
    refine (hw.const_mul 2).mono' (Measurable.aestronglyMeasurable (Measurable.tsum (fun n => (hmeas n).norm))) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (tsum_nonneg (fun n => norm_nonneg (F n t))), (hnorm t ht).tsum_eq]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (Real.sqrt_nonneg _)) (hh t ht).2.2
  have hlim : ∀ᵐ t ∂μ, HasSum (fun n => F n t) (kernel p z c t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (binom_half (hh t ht).1 (hh t ht).2.1).mul_right (weight p c t)
  have hsum : ∀ᵐ t ∂μ, Summable (fun n => ‖F n t‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hnorm t ht).summable
  have H := hasSum_integral_of_dominated_convergence (fun n t => ‖F n t‖)
    (fun n => (hmeas n).aestronglyMeasurable) (fun _ => ae_of_all _ (fun _ => le_rfl)) hsum hbd hlim
  have hi (n : ℕ) : (∫ t, F n t ∂μ) = Ring.choose (1 / 2 : ℝ) n * (-z) ^ n * S_mo_205906.generalizedUpperGamma (p - n) z c := by
    rw [S_mo_205906.generalizedUpperGamma, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := hz.trans ht
    have hr : Real.rpow t (p - ↑n - 1) = t ^ (p - 1) / t ^ n := by
      change t ^ (p - ↑n - 1) = _
      rw [show p - (n : ℝ) - 1 = (p - 1) - n by ring, Real.rpow_sub ht0, Real.rpow_natCast]
    simp only [F, weight, ← neg_div, div_pow, hr]
    ring
  simpa only [hi] using H

lemma change_sq {d z : ℝ} (hd : 0 < d) {f k : ℝ → ℝ}
    (he : ∀ x : ℝ, 0 < x → f x = (2 * x / d) * k (x ^ 2 / d + z)) :
    (IntegrableOn f (Ioi 0) ↔ IntegrableOn k (Ioi z)) ∧
      (∫ x in Ioi (0 : ℝ), f x) = ∫ t in Ioi z, k t := by
  let u : ℝ → ℝ := fun x => x ^ 2 / d + z
  have hm : StrictMonoOn u (Ioi 0) := by
    intro x hx y hy hxy
    change 0 < x at hx
    change 0 < y at hy
    have hs : x ^ 2 < y ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hxy) (add_pos hx hy)]
    change x ^ 2 / d + z < y ^ 2 / d + z
    linarith only [div_lt_div_of_pos_right hs hd]
  have him : u '' Ioi 0 = Ioi z := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      change z < x ^ 2 / d + z
      exact lt_add_of_pos_left _ (div_pos (pow_pos hx _) hd)
    · intro ht
      change z < t at ht
      have htd : 0 < (t - z) * d := mul_pos (sub_pos.mpr ht) hd
      refine ⟨Real.sqrt ((t - z) * d), Real.sqrt_pos.2 htd, ?_⟩
      dsimp [u]
      rw [Real.sq_sqrt htd.le]
      field_simp
      ring
  have hder : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt u (2 * x / d) (Ioi 0) x := by
    intro x hx
    exact (((hasDerivAt_pow 2 x).div_const d).add_const z |>.hasDerivWithinAt).congr_deriv (by simp)
  have hc : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), (|2 * x / d| • k (u x)) = f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    rw [abs_of_nonneg (by positivity), smul_eq_mul, he x hx]
  have h₁ := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hder hm.injOn k
  have h₂ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hm.injOn k
  rw [him] at h₁ h₂
  exact ⟨(h₁.trans (integrable_congr hc)).symm, (h₂.trans (integral_congr_ae hc)).symm⟩

lemma regular {d p z c k : ℝ} {f : ℝ → ℝ} (hd : 0 < d) (hp : 0 < p) (hz : 0 ≤ z)
    (hc : 0 < z ∨ 0 ≤ c)
    (he : ∀ x : ℝ, 0 < x → f x = (2 * x / d) * (k * kernel p z c (x ^ 2 / d + z))) :
    IntegrableOn f (Ioi 0) ∧
    (z = 0 → (∫ x in Ioi (0 : ℝ), f x) = k * S_mo_205906.generalizedUpperGamma p 0 c) ∧
    (0 < z → HasSum (fun n : ℕ => k * Ring.choose (1 / 2 : ℝ) n * (-z) ^ n *
      S_mo_205906.generalizedUpperGamma (p - n) z c) (∫ x in Ioi (0 : ℝ), f x)) := by
  have hw := weight_integrable hp hz hc
  obtain ⟨hint, heq⟩ := change_sq (z := z) hd (f := f) (k := fun t => k * kernel p z c t) he
  refine ⟨hint.mpr ((kernel_integrable hz hw).const_mul k), ?_, ?_⟩
  · intro hz'
    rw [heq, integral_const_mul, hz']
    simp [kernel, weight, S_mo_205906.generalizedUpperGamma]
  · intro hz'
    rw [heq, integral_const_mul]
    simpa only [mul_assoc] using (series hz' hw).mul_left k

lemma moment {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-(x ^ 2) / d)) (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0, x ^ 2 * Real.exp (-(x ^ 2) / d)) = d * Real.sqrt d * Real.sqrt Real.pi / 4 := by
  have H : (fun x : ℝ => x ^ 2 * Real.exp (-(x ^ 2) / d)) = fun x : ℝ => x ^ (2 : ℝ) * Real.exp (-(1 / d) * x ^ (2 : ℝ)) := by
    funext x
    simp only [show (2 : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [H]
  constructor
  · exact integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (one_div_pos.mpr hd)
  · rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (one_div_pos.mpr hd)]
    norm_num
    rw [Real.inv_rpow hd.le, ← Real.rpow_neg hd.le, neg_neg,
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
      Real.rpow_add hd, Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring

noncomputable def fi (a b σ lam x : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ((x ^ 2 * Real.exp (-(x ^ 2) / σ ^ 2) / σ) *
    (Real.exp (-lam / (a * x ^ 2 + b)) / Real.sqrt (a * x ^ 2 + b)))
noncomputable def gi (a b σ lam x : ℝ) : ℝ :=
  x * ProbabilityTheory.gaussianPDFReal 0 1 (lam / Real.sqrt (a * x ^ 2 + b)) *
    (x / σ ^ 2 * Real.exp (-(x ^ 2) / (2 * σ ^ 2)))

lemma gaussian {D : ℝ} (hD : 0 < D) (lam : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 (lam / Real.sqrt D) =
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(lam ^ 2) / (2 * D)) := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, div_pow, Real.sq_sqrt hD.le]
  congr 2
  ring

lemma transform {a b d L x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < d) (hx : 0 < x) :
    let z := b / (a * d)
    let u := x ^ 2 / d + z
    let D := a * x ^ 2 + b
    0 < D ∧
    Real.exp z * Real.exp (-u - (L / (a * d)) / u) = Real.exp (-(x ^ 2) / d) * Real.exp (-L / D) ∧
    Real.sqrt (1 - z / u) = Real.sqrt a * x / Real.sqrt D ∧
    Real.sqrt (1 - z / u) * Real.sqrt u = x / Real.sqrt d := by
  dsimp only
  let D := a * x ^ 2 + b
  let z := b / (a * d)
  let u := x ^ 2 / d + z
  have hD : 0 < D := add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_pos hx)) hb
  have hh : D = a * d * u := by
    dsimp [D, u, z]
    field_simp
  have hu : 0 < u := by dsimp [u, z]; positivity
  have H : 1 - z / u = a * x ^ 2 / D := by
    rw [hh]
    dsimp [u, z]
    field_simp
    ring
  refine ⟨hD, ?_, ?_, ?_⟩
  · change Real.exp z * Real.exp (-u - (L / (a * d)) / u) = _
    rw [← Real.exp_add, ← Real.exp_add, ← div_mul_eq_div_div, ← hh]
    congr 1
    dsimp [u]
    ring
  · change Real.sqrt (1 - z / u) = _
    rw [H, Real.sqrt_div (by positivity), Real.sqrt_mul ha.le, Real.sqrt_sq hx.le]
  · change Real.sqrt (1 - z / u) * Real.sqrt u = _
    have hq : 0 ≤ 1 - z / u := by rw [H]; positivity
    rw [← Real.sqrt_mul hq, show (1 - z / u) * u = x ^ 2 / d by rw [sub_mul, div_mul_cancel₀ _ hu.ne']; dsimp [u]; ring,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hx.le]

lemma fi_trans (a b σ lam : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hσ : 0 < σ) {x : ℝ} (hx : 0 < x) :
    let z := b / (a * σ ^ 2)
    let c := lam / (a * σ ^ 2)
    let k := σ * Real.exp z / (4 * Real.pi * Real.sqrt a)
    fi a b σ lam x = (2 * x / σ ^ 2) * (k * kernel 1 z c (x ^ 2 / σ ^ 2 + z)) := by
  dsimp only
  obtain ⟨hD, he, hs, _⟩ := transform (L := lam) ha hb (sq_pos_of_pos hσ) hx
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsD : 0 < Real.sqrt (a * x ^ 2 + b) := Real.sqrt_pos.2 hD
  unfold fi kernel weight
  simp only [sub_self, Real.rpow_zero, one_mul]
  rw [hs]
  calc
    _ = x ^ 2 / (2 * Real.pi * σ * Real.sqrt (a * x ^ 2 + b)) *
        (Real.exp (-(x ^ 2) / σ ^ 2) * Real.exp (-lam / (a * x ^ 2 + b))) := by ring
    _ = _ := by rw [← he]; field_simp; norm_num

lemma gi_trans (a b σ lam : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hσ : 0 < σ) {x : ℝ} (hx : 0 < x) :
    let z := b / (2 * a * σ ^ 2)
    let c := lam ^ 2 / (4 * a * σ ^ 2)
    let k := σ * Real.exp z / Real.sqrt Real.pi
    gi a b σ lam x = (2 * x / (2 * σ ^ 2)) * (k * kernel (3 / 2) z c (x ^ 2 / (2 * σ ^ 2) + z)) := by
  have hde : 2 * a * σ ^ 2 = a * (2 * σ ^ 2) := by ring
  have hce : lam ^ 2 / (4 * a * σ ^ 2) = (lam ^ 2 / 2) / (a * (2 * σ ^ 2)) := by ring
  simp only [hde, hce]
  obtain ⟨hD, he, _, hs⟩ := transform (L := lam ^ 2 / 2) ha hb (show 0 < 2 * σ ^ 2 by positivity) hx
  unfold gi kernel weight
  rw [gaussian hD, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  simp only [← mul_assoc (√(1 - b / (a * (2 * σ ^ 2)) / (x ^ 2 / (2 * σ ^ 2) + b / (a * (2 * σ ^ 2)))))]
  rw [hs, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)) (σ ^ 2), Real.sqrt_sq hσ.le,
    Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)) Real.pi]
  have he' : -(lam ^ 2) / (2 * (a * x ^ 2 + b)) = -(lam ^ 2 / 2) / (a * x ^ 2 + b) := by
    rw [← div_div]
    congr 1
    ring
  rw [he']
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hs2 : 0 < Real.sqrt 2 := by positivity
  calc
    _ = x ^ 2 / (σ ^ 2 * Real.sqrt 2 * Real.sqrt Real.pi) *
        (Real.exp (-(x ^ 2) / (2 * σ ^ 2)) * Real.exp (-(lam ^ 2 / 2) / (a * x ^ 2 + b))) := by ring
    _ = _ := by rw [← he]; field_simp

lemma fi_zero {b σ lam : ℝ} (hb : 0 < b) (hσ : 0 < σ) :
    IntegrableOn (fi 0 b σ lam) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), fi 0 b σ lam x) = σ ^ 2 * Real.exp (-lam / b) / (8 * Real.sqrt Real.pi * Real.sqrt b) := by
  have hf : fi 0 b σ lam = fun x => (Real.exp (-lam / b) / (2 * Real.pi * σ * Real.sqrt b)) *
      (x ^ 2 * Real.exp (-(x ^ 2) / σ ^ 2)) := by
    funext x
    simp only [fi, zero_mul, zero_add]
    ring
  obtain ⟨hi, he⟩ := moment (sq_pos_of_pos hσ)
  rw [hf]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he, Real.sqrt_sq hσ.le]
  have hs := Real.sq_sqrt Real.pi_pos.le
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hb' : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  field_simp
  linear_combination 8 * hs

lemma gi_zero {b σ lam : ℝ} (hb : 0 < b) (hσ : 0 < σ) :
    IntegrableOn (gi 0 b σ lam) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), gi 0 b σ lam x) = (σ / 2) * Real.exp (-(lam ^ 2) / (2 * b)) := by
  have hf : gi 0 b σ lam = fun x => (Real.exp (-(lam ^ 2) / (2 * b)) / (σ ^ 2 * Real.sqrt (2 * Real.pi))) *
      (x ^ 2 * Real.exp (-(x ^ 2) / (2 * σ ^ 2))) := by
    funext x
    simp only [gi, zero_mul, zero_add, gaussian hb]
    ring
  obtain ⟨hi, he⟩ := moment (show 0 < 2 * σ ^ 2 by positivity)
  rw [hf]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_sq hσ.le]
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hs : 0 < Real.sqrt (2 : ℝ) := by positivity
  field_simp
  ring

lemma fi_diverge {a σ lam : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hl : lam < 0) :
    (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (fi a 0 σ lam x)) = ⊤ := by
  let c := lam / (a * σ ^ 2)
  let k := σ * Real.exp 0 / (4 * Real.pi * Real.sqrt a)
  have hk : 0 < k := by dsimp [k]; positivity
  have hc : c < 0 := div_neg_of_neg_of_pos hl (by positivity)
  have he : ∀ x : ℝ, 0 < x → fi a 0 σ lam x = (2 * x / σ ^ 2) * (k * kernel 1 0 c (x ^ 2 / σ ^ 2 + 0)) := by
    intro x hx
    simpa only [k, c, zero_div] using fi_trans a 0 σ lam ha le_rfl hσ hx
  by_contra H
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fi a 0 σ lam := by
    filter_upwards with x
    unfold fi
    positivity
  have hm : Measurable (fi a 0 σ lam) := by unfold fi; fun_prop
  have hi : IntegrableOn (fi a 0 σ lam) (Ioi 0) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).2 (lt_top_iff_ne_top.2 H)⟩
  exact kernel_diverge hc ((integrable_const_mul_iff hk.ne'.isUnit _).mp ((change_sq (sq_pos_of_pos hσ) he).1.mp hi))

end OMA.MO205906

open OMA.MO205906

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_205906.main := by
  intro a b σ lam hσ ha hb hab
  let f := fi a b σ lam
  let g := gi a b σ lam
  let I := ∫ x in Ioi (0 : ℝ), f x
  let E := ∫ x in Ioi (0 : ℝ), g x
  change (if b = 0 ∧ lam < 0 then (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (f x)) = ⊤
    else IntegrableOn f (Ioi 0) ∧ (if a = 0 then
      I = σ ^ 2 * Real.exp (-lam / b) / (8 * Real.sqrt Real.pi * Real.sqrt b)
    else if b = 0 then I = _ else HasSum _ I)) ∧
    (IntegrableOn g (Ioi 0) ∧ (if a = 0 then E = (σ / 2) * Real.exp (-(lam ^ 2) / (2 * b))
    else if b = 0 then E = _ else HasSum _ E))
  by_cases hA : a = 0
  · have hb' : 0 < b := hab.resolve_left (by simp [hA])
    rw [if_neg (fun h => hb'.ne' h.1), if_pos hA, if_pos hA]
    subst a
    exact ⟨fi_zero hb' hσ, gi_zero hb' hσ⟩
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hA)
  simp only [if_neg hA]
  constructor
  · by_cases hB : b = 0 ∧ lam < 0
    · rw [if_pos hB]
      rcases hB with ⟨rfl, hl⟩
      exact fi_diverge ha' hσ hl
    · rw [if_neg hB]
      let z := b / (a * σ ^ 2)
      let c := lam / (a * σ ^ 2)
      let k := σ * Real.exp z / (4 * Real.pi * Real.sqrt a)
      have hz : 0 ≤ z := by dsimp [z]; positivity
      have hc : 0 < z ∨ 0 ≤ c := by
        by_cases hb₀ : b = 0
        · right
          have hl : 0 ≤ lam := le_of_not_gt (fun h => hB ⟨hb₀, h⟩)
          dsimp [c]
          positivity
        · left
          have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb₀)
          dsimp [z]
          positivity
      obtain ⟨hi, hzero, hpos⟩ := regular (p := 1) (k := k) (sq_pos_of_pos hσ) zero_lt_one hz hc
        (fun x hx => fi_trans a b σ lam ha' hb hσ hx)
      refine ⟨hi, ?_⟩
      by_cases hb₀ : b = 0
      · rw [if_pos hb₀]
        exact hzero (by simp [z, hb₀])
      · rw [if_neg hb₀]
        have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb₀)
        exact hpos (by dsimp [z]; positivity)
  · let z := b / (2 * a * σ ^ 2)
    let c := lam ^ 2 / (4 * a * σ ^ 2)
    let k := σ * Real.exp z / Real.sqrt Real.pi
    have hz : 0 ≤ z := by dsimp [z]; positivity
    have hc : 0 ≤ c := by dsimp [c]; positivity
    obtain ⟨hi, hzero, hpos⟩ := regular (p := 3 / 2) (k := k) (show 0 < 2 * σ ^ 2 by positivity)
      (by norm_num) hz (Or.inr hc) (fun x hx => gi_trans a b σ lam ha' hb hσ hx)
    refine ⟨hi, ?_⟩
    by_cases hb₀ : b = 0
    · rw [if_pos hb₀]
      exact hzero (by simp [z, hb₀])
    · rw [if_neg hb₀]
      have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb₀)
      exact hpos (by dsimp [z]; positivity)
