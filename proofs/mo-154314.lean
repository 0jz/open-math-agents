import OMAStatements.S_mo_154314

open Real Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

namespace OMA.ChiProof

noncomputable def expo (r b t : ℝ) : ℝ :=
  (r^2 - 1) * log (1 + t/r) - (r+b)*t

noncomputable def ker (r b t : ℝ) : ℝ :=
  if -r < t then exp (expo r b t) else 0

noncomputable def target (b t : ℝ) : ℝ := -(t^2)/2 - b*t

noncomputable def limker (b t : ℝ) : ℝ := exp (target b t)

lemma tay {u : ℝ} (hu : |u| ≤ 1/2) :
    |log (1+u) - u + u^2/2| ≤ 2*|u|^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 2
  simp [Finset.sum_range_succ, abs_neg] at h
  have he : log (1+u) - u + u^2/2 = (∑ i ∈ Finset.range 2, (-u)^(i+1)/(↑i+1)) + log (1- -u) := by
    rw [sub_neg_eq_add]
    norm_num [Finset.sum_range_succ]
    ring
  have h' : |log (1+u) - u + u^2/2| ≤ |u|^3 / (1-|u|) := by
    rw [he]
    simpa [Finset.sum_range_succ] using h
  refine h'.trans ((div_le_iff₀ (by linarith : 0 < 1-|u|)).2 ?_)
  nlinarith [mul_nonneg (pow_nonneg (abs_nonneg u) 3) (show 0 ≤ 1/2-|u| by linarith)]

lemma local_exp {r R t : ℝ} (hr : 1 ≤ r) (hR : 2*R ≤ r) (ht : |t| ≤ R) (b : ℝ) :
    |expo r b t - target b t| ≤ (2*R^3 + R^2/2 + R)/r := by
  have rp : 0 < r := by linarith
  have Rn := (abs_nonneg t).trans ht
  have hA : 0 ≤ r^2-1 := by nlinarith
  have hU : |t/r| ≤ 1/2 := by
    rw [abs_div, abs_of_pos rp, div_le_iff₀ rp]
    linarith
  let E := log (1+t/r) - t/r + (t/r)^2/2
  have hE : |E| ≤ 2*|t/r|^3 := tay hU
  have he : expo r b t - target b t = (r^2-1)*E + (t/r)^2/2 - t/r := by
    unfold expo target E
    field_simp
    ring
  have h₃ : |t/r| ≤ R/r := by rw [abs_div, abs_of_pos rp]; gcongr
  have h₁ : |(r^2-1)*E| ≤ 2*R^3/r := calc
    _ = (r^2-1)*|E| := by rw [abs_mul, abs_of_nonneg hA]
    _ ≤ r^2*(2*(R/r)^3) := mul_le_mul (by linarith) (hE.trans (by gcongr)) (abs_nonneg _) (sq_nonneg _)
    _ = _ := by field_simp
  have h₂ : |(t/r)^2/2| ≤ R^2/2/r := by
    rw [abs_of_nonneg (by positivity), div_pow]
    have hsq : t^2 ≤ R^2 := by nlinarith [sq_abs t, mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ R+|t| by positivity)]
    calc
      _ ≤ (R^2/r^2)/2 := by gcongr
      _ ≤ _ := by
        rw [div_right_comm]
        gcongr
        nlinarith
  rw [he]
  calc
    _ ≤ |(r^2-1)*E + (t/r)^2/2| + |t/r| := abs_sub _ _
    _ ≤ (|(r^2-1)*E| + |(t/r)^2/2|) + |t/r| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by rw [add_div, add_div]; gcongr

lemma local_event (b R η : ℝ) (hη : 0 < η) :
    ∀ᶠ r : ℝ in atTop, ∀ t, |t| ≤ R → -r < t ∧ |expo r b t - target b t| < η := by
  filter_upwards [eventually_ge_atTop (max 1 (max (2*R+1) ((2*R^3+R^2/2+R)/η+1)))] with r hr t ht
  have h1 := (le_max_left _ _).trans hr
  have h2 := (le_max_left (2*R+1) ((2*R^3+R^2/2+R)/η+1)).trans ((le_max_right _ _).trans hr)
  have h3 := (le_max_right (2*R+1) ((2*R^3+R^2/2+R)/η+1)).trans ((le_max_right _ _).trans hr)
  refine ⟨by linarith [abs_le.mp ht], (local_exp h1 (by linarith) ht b).trans_lt ?_⟩
  have hh : (2*R^3+R^2/2+R)/η < r := by linarith
  have hh' := (div_lt_iff₀ hη).mp hh
  apply (div_lt_iff₀ (by linarith : 0 < r)).2
  linarith

lemma slope {r b t : ℝ} (hr : 1 ≤ r) (ht : -r < t) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    c * expo r b t ≤ expo r b (c*t) := by
  have rp : 0 < r := by linarith
  have hu : 0 < 1+t/r := by
    have H := (lt_div_iff₀ rp).2 (show (-1)*r < t by linarith)
    linarith
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (show 1+t/r ∈ Ioi (0:ℝ) from hu)
    (show (1:ℝ) ∈ Ioi (0:ℝ) by norm_num) hc (sub_nonneg.mpr hc') (show c+(1-c)=1 by ring)
  have hl : c * log (1+t/r) ≤ log (1+(c*t)/r) := by
    simpa only [smul_eq_mul, log_one, mul_zero, add_zero,
      show c*(1+t/r) + (1-c)*1 = 1+c*t/r by ring] using h
  have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ r^2-1 by nlinarith)
  unfold expo
  linarith

lemma ker_nonneg (r b t : ℝ) : 0 ≤ ker r b t := by unfold ker; split <;> positivity

lemma tail {r b : ℝ} (hr : 1 ≤ r) (hp : expo r b 6 ≤ -6) (hn : expo r b (-6) ≤ -6) {t : ℝ} (ht : 6 ≤ |t|) :
    ker r b t ≤ exp (-|t|) := by
  unfold ker
  split
  next h =>
    apply exp_le_exp.mpr
    have ha : 0 < |t| := by linarith
    let c := 6/|t|
    have hc : 0 < c := by dsimp [c]; positivity
    have hc' : c ≤ 1 := by dsimp [c]; exact (div_le_one ha).2 ht
    have hb : c * expo r b t ≤ -6 := (slope hr h hc.le hc').trans (by
      rcases le_total 0 t with ht'|ht'
      · have he : c*t=6 := by dsimp [c]; rw [abs_of_nonneg ht']; field_simp [show t ≠ 0 by simpa [abs_of_nonneg ht'] using ha.ne']
        rwa [he]
      · have he : c*t = -6 := by dsimp [c]; rw [abs_of_nonpos ht']; field_simp [show t ≠ 0 by rintro rfl; simp at ha]
        rwa [he])
    have hct : c * (-|t|) = -6 := by dsimp [c]; field_simp
    exact le_of_mul_le_mul_left (hb.trans_eq hct.symm) hc
  next => positivity

lemma point_bound {b : ℝ} (hb : |b| ≤ 1) (t : ℝ) : target b t ≤ 1 := by
  have hbb : b^2 ≤ 1 := by nlinarith [sq_abs b, mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1+|b| by positivity)]
  unfold target
  nlinarith [sq_nonneg (t+b)]

lemma tails_target {b t : ℝ} (hb : |b| ≤ 1) (ht : 6 ≤ |t|) : target b t ≤ -|t| := by
  have h : -(b*t) ≤ |t| := calc
    _ ≤ |b*t| := neg_le_abs _
    _ = |b| * |t| := abs_mul _ _
    _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    _ = _ := one_mul _
  have ht' := mul_nonneg (abs_nonneg t) (show 0 ≤ |t|-6 by linarith)
  unfold target
  nlinarith [sq_abs t]

lemma tail_event {b : ℝ} (hb : |b| ≤ 1) :
    ∀ᶠ r : ℝ in atTop, ∀ t, 6 ≤ |t| → ker r b t ≤ exp (-|t|) := by
  filter_upwards [local_event b 6 1 (by norm_num), eventually_ge_atTop (1:ℝ)] with r hr h1
  have H (t : ℝ) (ht : |t| = 6) : expo r b t ≤ -6 := by
    have ht' : t = 6 ∨ t = -6 := by rwa [abs_eq (by norm_num : (0:ℝ) ≤ 6)] at ht
    have hb' := abs_le.mp hb
    have he := (abs_lt.mp (hr t ht.le).2).2
    rcases ht' with rfl|rfl <;> norm_num [target] at he ⊢ <;> linarith
  exact fun t ht => tail h1 (H 6 (by norm_num)) (H (-6) (by norm_num)) ht

lemma diff_exp {x y η : ℝ} (h : |x-y| ≤ η) (hη : η ≤ 1/2) (hy : y ≤ 1) :
    |exp x-exp y| ≤ 2*exp 1*η := by
  have hn : 0 ≤ η := (abs_nonneg _).trans h
  have hl : 1-η ≤ exp (x-y) := by linarith [Real.add_one_le_exp (x-y), (abs_le.mp h).1]
  have hu : exp (x-y) ≤ 1+2*η := by
    calc
      _ ≤ exp η := exp_le_exp.mpr (abs_le.mp h).2
      _ ≤ 1/(1-η) := exp_bound_div_one_sub_of_interval hn (by linarith)
      _ ≤ _ := (div_le_iff₀ (by linarith : 0 < 1-η)).2 (by nlinarith [mul_nonneg hn (show 0 ≤ 1/2-η by linarith)])
  have hab : |exp (x-y)-1| ≤ 2*η := abs_le.mpr ⟨by linarith, by linarith⟩
  have he : exp x-exp y = exp y * (exp (x-y)-1) := by
    rw [mul_sub, mul_one, ← exp_add, show y+(x-y)=x by ring]
  rw [he, abs_mul, abs_of_pos (exp_pos y)]
  calc
    _ ≤ exp 1 * (2*η) := mul_le_mul (exp_le_exp.mpr hy) hab (abs_nonneg _) (exp_pos _).le
    _ = _ := by ring

lemma ker_uniform {b : ℝ} (hb : |b| ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ t, |ker r b t - limker b t| < ε := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))) : ∀ᶠ u : ℝ in atTop, exp (-u) < ε/2)
  let η := min (1/2) (ε/(4*exp 1))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  filter_upwards [tail_event hb, local_event b (max R 6) η hη] with r hr hl t
  by_cases ht : |t| ≤ max R 6
  · obtain ⟨hs, he⟩ := hl t ht
    rw [ker, if_pos hs, limker]
    have h := diff_exp he.le (min_le_left _ _) (point_bound hb t)
    have h' : 2*exp 1*η ≤ ε/2 := by
      have hm : η ≤ ε/(4*exp 1) := min_le_right _ _
      have hm' := (le_div_iff₀ (show 0 < 4*exp 1 by positivity)).1 hm
      linarith
    exact h.trans_lt (h'.trans_lt (by linarith))
  · have htR : R ≤ |t| := (le_max_left _ _).trans (le_of_not_ge ht)
    have ht6 : 6 ≤ |t| := (le_max_right _ _).trans (le_of_not_ge ht)
    have hk := (hr t ht6).trans_lt (hR |t| htR)
    have hl' := (exp_le_exp.mpr (tails_target hb ht6)).trans_lt (hR |t| htR)
    have h₀ := ker_nonneg r b t
    have h₁ : 0 ≤ limker b t := (exp_pos _).le
    change limker b t < ε/2 at hl'
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma major {b : ℝ} (hb : |b| ≤ 1) :
    ∀ᶠ r : ℝ in atTop, ∀ t, ker r b t ≤ exp 8 * exp (-|t|) := by
  filter_upwards [tail_event hb, local_event b 6 1 (by norm_num)] with r hr hl t
  by_cases ht : |t| ≤ 6
  · obtain ⟨hs, he⟩ := hl t ht
    rw [ker, if_pos hs, ← exp_add]
    apply exp_le_exp.mpr
    linarith [(abs_lt.mp he).2, point_bound hb t]
  · refine (hr t (le_of_not_ge ht)).trans ?_
    have h8 : 1 ≤ exp (8:ℝ) := by rw [← exp_zero]; exact exp_le_exp.mpr (by norm_num)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h8 (exp_pos (-|t|)).le

lemma exp_abs_int : Integrable (fun t : ℝ => exp (-|t|)) := by
  let f := (Ioi (0:ℝ)).indicator (fun t => exp (-t))
  have hf : Integrable f := by
    apply (integrable_indicator_iff measurableSet_Ioi).2
    simpa only [neg_one_mul] using exp_neg_integrableOn_Ioi 0 (by norm_num : (0:ℝ)<1)
  have hg : Integrable (fun t : ℝ => f (-t)) := by
    simpa only [neg_one_mul] using hf.comp_mul_left' (R := (-1:ℝ)) (by norm_num)
  refine (hf.add hg).congr ?_
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with t ht
  change f t + f (-t) = exp (-|t|)
  rcases lt_or_gt_of_ne ht with h|h
  · simp [f, abs_of_neg h, not_lt.mpr h.le, h]
  · simp [f, abs_of_pos h, h, not_lt.mpr (show -t ≤ 0 by linarith)]

lemma integral_limit : Tendsto (fun r : ℝ => ∫ t, ker r 0 t) atTop (𝓝 (sqrt (2*π))) := by
  have hlim : (∫ t, limker 0 t) = sqrt (2*π) := calc
    _ = ∫ t : ℝ, exp (-(1/2)*t^2) := by
      congr 1
      funext t
      unfold limker target
      congr 1
      ring
    _ = _ := by rw [integral_gaussian]; congr 1; ring
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => exp 8 * exp (-|t|)) ?_ ?_ (exp_abs_int.const_mul _) ?_
  · apply Eventually.of_forall
    intro r
    have hm : Measurable (ker r 0) := by
      unfold ker
      refine Measurable.ite (measurableSet_Ioi (a := -r)) ?_ measurable_const
      unfold expo
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [major (b := 0) (by norm_num)] with r hr
    exact ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (ker_nonneg _ _ _)]; exact hr t
  · apply ae_of_all
    intro t
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [ker_uniform (b := 0) (by norm_num) ε hε] with r hr
    simpa only [Real.dist_eq] using hr t

noncomputable def coeff (r : ℝ) : ℝ := 2*r * gammaPDFReal (r^2) (1/2) (2*r^2)

lemma scaled {r : ℝ} (hr : 1 < r) (b t : ℝ) :
    2*r * gammaPDFReal (r^2) (1/2) (2*r^2 + 2*r*t) * exp (-b*t) = coeff r * ker r b t := by
  have hp : 0 < r := by linarith
  have hs : 0 < 2*r^2 := by positivity
  have hh : 2*r^2 + 2*r*t = (2*r^2)*(1+t/r) := by field_simp
  by_cases ht : -r < t
  · have hu : 0 < 1+t/r := by
      have H := (lt_div_iff₀ hp).2 (show (-1)*r < t by linarith)
      linarith
    have hv : 0 < 2*r^2+2*r*t := by rw [hh]; positivity
    unfold coeff ker expo gammaPDFReal
    rw [if_pos ht, if_pos hs.le, if_pos hv.le]
    have hpow : (2*r^2+2*r*t) ^ (r^2-1) = (2*r^2) ^ (r^2-1) * exp (log (1+t/r)*(r^2-1)) := by
      rw [hh, mul_rpow hs.le hu.le, rpow_def_of_pos hu]
    rw [hpow]
    have he : exp (log (1+t/r)*(r^2-1)) * exp (-(1/2*(2*r^2+2*r*t))) * exp (-b*t) =
        exp (-(1/2*(2*r^2))) * exp ((r^2-1)*log (1+t/r)-(r+b)*t) := by
      simp only [← exp_add]
      congr 1
      ring
    calc
      _ = (2*r * ((1/2 : ℝ) ^ (r^2) / Gamma (r^2) * (2*r^2) ^ (r^2-1))) *
        (exp (log (1+t/r)*(r^2-1)) * exp (-(1/2*(2*r^2+2*r*t))) * exp (-b*t)) := by ring
      _ = _ := by rw [he]; ring
  · rw [ker, if_neg ht, mul_zero]
    have hv : 2*r^2+2*r*t ≤ 0 := by nlinarith [mul_nonneg (show 0 ≤ 2*r by positivity) (show 0 ≤ -r-t by linarith)]
    rcases hv.lt_or_eq with h|h
    · simp [gammaPDFReal, not_le.mpr h]
    · have hpow : r^2 - 1 ≠ 0 := by nlinarith [mul_pos (show 0 < r-1 by linarith) (show 0 < r+1 by linarith)]
      simp [h, gammaPDFReal, zero_rpow hpow]

lemma gamma_int {a : ℝ} (ha : 0 < a) : (∫ t, gammaPDFReal a (1/2) t) = 1 := by
  have h : 0 < (1/2 : ℝ) := by norm_num
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gammaPDFReal_nonneg ha h))
    (measurable_gammaPDFReal _ _).aestronglyMeasurable]
  change (∫⁻ t, gammaPDF a (1/2) t).toReal = 1
  rw [lintegral_gammaPDF_eq_one ha h, ENNReal.toReal_one]

lemma norm_int {r : ℝ} (hr : 1 < r) : coeff r = (∫ t, ker r 0 t)⁻¹ := by
  have hr' : 0 < r := by linarith
  have hpos : 0 < 2*r := by linarith
  have hsq : 0 < r^2 := by positivity
  have h1 : (∫ t, coeff r * ker r 0 t) = 1 := by
    have hpt (t : ℝ) : coeff r * ker r 0 t = 2*r * gammaPDFReal (r^2) (1/2) (2*r*t + 2*r^2) := by
      simpa [add_comm (2*r*t)] using (scaled hr 0 t).symm
    simp_rw [hpt]
    rw [integral_const_mul]
    rw [Measure.integral_comp_mul_left (fun z => gammaPDFReal (r^2) (1/2) (z + 2*r^2)) (2*r)]
    rw [integral_add_right_eq_self, gamma_int hsq, smul_eq_mul, abs_of_pos (inv_pos.mpr hpos), mul_one, mul_inv_cancel₀ hpos.ne']
  rw [integral_const_mul] at h1
  have hn : (∫ t, ker r 0 t) ≠ 0 := by intro h; rw [h,mul_zero] at h1; exact zero_ne_one h1
  rw [← one_div]
  exact (eq_div_iff hn).2 h1

lemma coeff_limit : Tendsto coeff atTop (𝓝 ((sqrt (2*π))⁻¹)) := by
  have hpos : 0 < sqrt (2*π) := sqrt_pos.2 (by positivity)
  refine (integral_limit.inv₀ hpos.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  exact (norm_int hr).symm

lemma toph : Tendsto (fun k : PNat => sqrt (((k : ℕ) : ℝ)/2)) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  obtain ⟨n, hn⟩ := exists_nat_ge (2*R^2)
  filter_upwards [eventually_ge_atTop (⟨n+1, Nat.succ_pos _⟩ : PNat)] with k hk
  have hnk : n ≤ (k : ℕ) := le_trans (Nat.le_succ n) hk
  have hnr : (n:ℝ) ≤ ((k:ℕ):ℝ) := by exact_mod_cast hnk
  calc
    R ≤ |R| := le_abs_self _
    _ = sqrt (R^2) := (sqrt_sq_eq_abs _).symm
    _ ≤ _ := sqrt_le_sqrt (by linarith)

lemma lognormal_pos {x : ℝ} (hx : 0 < x) :
    OMA.S_mo_154314.standardLognormalPDF x = (sqrt (2*π))⁻¹ * limker 1 (log x) := by
  rw [OMA.S_mo_154314.standardLognormalPDF, if_pos hx, gaussianPDFReal, limker, target]
  simp only [NNReal.coe_one, mul_one, sub_zero, div_eq_mul_inv]
  have hinv : x⁻¹ = exp (-(log x)) := by rw [exp_neg, exp_log hx]
  rw [hinv, mul_assoc, ← exp_add]
  congr 2
  ring

lemma sqrt_aux (k : PNat) : 2*sqrt (((k:ℕ):ℝ)/2) = sqrt (2*((k:ℕ):ℝ)) := by
  rw [← sqrt_sq (by norm_num : 0 ≤ (2:ℝ)), ← sqrt_mul (sq_nonneg (2:ℝ))]
  congr 1
  ring

lemma chi_pos {k : PNat} {x : ℝ} (hx : 0 < x) (hr : 1 < sqrt (((k:ℕ):ℝ)/2)) :
    OMA.S_mo_154314.expNormalizedChiSquarePDF k x =
      coeff (sqrt (((k:ℕ):ℝ)/2)) * ker (sqrt (((k:ℕ):ℝ)/2)) 1 (log x) := by
  let r := sqrt (((k:ℕ):ℝ)/2)
  have hr' : 1 < r := hr
  have hsq : r^2 = ((k:ℕ):ℝ)/2 := sq_sqrt (by positivity)
  have hn : ((k:ℕ):ℝ) = 2*r^2 := by linarith
  simp only [OMA.S_mo_154314.expNormalizedChiSquarePDF, if_pos hx]
  rw [← sqrt_aux k]
  change (2*r/x) * gammaPDFReal (((k:ℕ):ℝ)/2) (1/2) (((k:ℕ):ℝ)+2*r*log x) = coeff r * ker r 1 (log x)
  rw [← hsq, hn, ← scaled hr', neg_one_mul, exp_neg, exp_log hx]
  ring

lemma prod_event (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ t, |coeff r*ker r 1 t - (sqrt (2*π))⁻¹ * limker 1 t| < ε := by
  let c := (sqrt (2*π))⁻¹
  let M := |c|+1
  have hM : 0 < M := by dsimp [M]; positivity
  have he : 0 < exp 1 := exp_pos _
  have hce : ∀ δ > 0, ∀ᶠ r : ℝ in atTop, |coeff r-c| < δ := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 coeff_limit
  filter_upwards [hce 1 (by norm_num), hce (ε/(2*exp 1)) (by positivity),
    ker_uniform (b := 1) (by norm_num) (ε/(2*M)) (by positivity)] with r hr hrc hru t
  have hcoef : |coeff r| ≤ M := calc
    _ = |(coeff r-c) + c| := by ring_nf
    _ ≤ |coeff r-c|+|c| := abs_add_le _ _
    _ ≤ M := by dsimp [M]; linarith
  have hl : |limker 1 t| ≤ exp 1 := by
    unfold limker
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (point_bound (by norm_num) t)
  have h₁ : |coeff r * (ker r 1 t - limker 1 t)| ≤ ε/2 := by
    rw [abs_mul]
    calc
      _ ≤ M * (ε/(2*M)) := mul_le_mul hcoef (hru t).le (abs_nonneg _) hM.le
      _ = _ := by field_simp
  have h₂ : |(coeff r-c)*limker 1 t| < ε/2 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*exp 1)).1 hrc
    rw [abs_mul]
    calc
      _ ≤ |coeff r-c| * exp 1 := mul_le_mul_of_nonneg_left hl (abs_nonneg _)
      _ < _ := by linarith
  change |coeff r*ker r 1 t - c*limker 1 t| < ε
  rw [show coeff r*ker r 1 t - c*limker 1 t = coeff r*(ker r 1 t-limker 1 t)+(coeff r-c)*limker 1 t by ring]
  exact (abs_add_le _ _).trans_lt (by linarith)

end OMA.ChiProof

open OMA.ChiProof

theorem OMA.solution : type_of% @OMA.S_mo_154314.main := by
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  filter_upwards [toph.eventually (prod_event ε hε), toph.eventually (eventually_gt_atTop (1:ℝ))] with k hk hr x
  by_cases hx : 0 < x
  · rw [dist_comm, Real.dist_eq, chi_pos hx hr, lognormal_pos hx]
    exact hk (log x)
  · simpa only [OMA.S_mo_154314.expNormalizedChiSquarePDF, OMA.S_mo_154314.standardLognormalPDF, if_neg hx, dist_self] using hε
