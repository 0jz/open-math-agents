import OMAStatements.S_mo_162982

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.Zyg

noncomputable abbrev mid (a b : ℝ) := (a+b)/2
noncomputable def slope (f : ℝ → ℝ) (a b : ℝ) := (f b - f a)/(b-a)
noncomputable def sl (f : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, a, b, _ => slope f a b
  | n+1, a, b, x => if x ≤ mid a b then sl f n a (mid a b) x else sl f n (mid a b) b x

lemma sl_meas (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) : Measurable (sl f n a b) := by
  induction n generalizing a b with
  | zero => exact measurable_const
  | succ n ih => exact (ih a (mid a b)).piecewise measurableSet_Iic (ih (mid a b) b)

lemma sl_bound (f Φ : ℝ → ℝ) (n : ℕ) (a b : ℝ) : ∃ B : ℝ, ∀ x, |Φ (sl f n a b x)| ≤ B := by
  induction n generalizing a b with
  | zero => exact ⟨|Φ (slope f a b)|, fun _ => le_rfl⟩
  | succ n ih =>
    obtain ⟨A,hA⟩ := ih a (mid a b)
    obtain ⟨B,hB⟩ := ih (mid a b) b
    refine ⟨max A B, fun x => ?_⟩
    rw [sl]
    split_ifs
    · exact (hA x).trans (le_max_left _ _)
    · exact (hB x).trans (le_max_right _ _)

lemma sl_int {f Φ : ℝ → ℝ} (hΦ : Measurable Φ) (n : ℕ) (a b u v : ℝ) :
    IntervalIntegrable (fun x => Φ (sl f n a b x)) volume u v := by
  obtain ⟨B,hB⟩ := sl_bound f Φ n a b
  apply intervalIntegrable_iff.mpr
  have : IsFiniteMeasure (volume.restrict (uIoc u v)) := isFiniteMeasure_restrict.mpr (by simp [Real.volume_uIoc])
  exact Integrable.of_bound (hΦ.comp (sl_meas f n a b)).aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)

lemma sl_left (f Φ : ℝ → ℝ) (n : ℕ) {a b u v : ℝ}
    (huv : u ≤ v) (hv : v ≤ mid a b) :
    (∫ x in u..v, Φ (sl f (n+1) a b x)) = ∫ x in u..v, Φ (sl f n a (mid a b) x) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le huv]
  intro x hx
  simp [sl, hx.2.trans hv]

lemma sl_right (f Φ : ℝ → ℝ) (n : ℕ) {a b u v : ℝ}
    (huv : u ≤ v) (hu : mid a b ≤ u) :
    (∫ x in u..v, Φ (sl f (n+1) a b x)) = ∫ x in u..v, Φ (sl f n (mid a b) b x) := by
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  simp [sl, not_le.mpr (hu.trans_lt hx.1)]

lemma sl_split {f Φ : ℝ → ℝ} (hΦ : Measurable Φ) (n : ℕ) {a b v : ℝ}
    (ha : a ≤ mid a b) (hv : mid a b ≤ v) :
    (∫ x in a..v, Φ (sl f (n+1) a b x)) =
      (∫ x in a..mid a b, Φ (sl f n a (mid a b) x)) +
      (∫ x in mid a b..v, Φ (sl f n (mid a b) b x)) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (sl_int hΦ (n+1) a b a (mid a b)) (sl_int hΦ (n+1) a b (mid a b) v)]
  rw [sl_left f Φ n ha le_rfl, sl_right f Φ n hv le_rfl]

lemma sl_total (f : ℝ → ℝ) (n : ℕ) {a b : ℝ} (h : a < b) :
    (∫ x in a..b, sl f n a b x) = f b - f a := by
  induction n generalizing a b with
  | zero =>
    simp only [sl, intervalIntegral.integral_const, smul_eq_mul, slope]
    field_simp [ne_of_gt (sub_pos.mpr h)]
  | succ n ih =>
    have h1 : a < mid a b := by dsimp [mid]; linarith
    have h2 : mid a b < b := by dsimp [mid]; linarith
    rw [show (∫ x in a..b, sl f (n+1) a b x) =
      (∫ x in a..b, id (sl f (n+1) a b x)) from rfl,
      sl_split measurable_id n h1.le h2.le]
    exact (congrArg₂ (· + ·) (ih h1) (ih h2)).trans (by ring)

lemma slope_energy (f : ℝ → ℝ) {a b : ℝ} (h : a < b) :
    (slope f a (mid a b))^2 + (slope f (mid a b) b)^2 =
      2 * ((slope f a b)^2 + ((f b + f a - 2 * f (mid a b))/(b-a))^2) := by
  have h1 : mid a b - a = (b-a)/2 := by dsimp [mid]; ring
  have h2 : b - mid a b = (b-a)/2 := by dsimp [mid]; ring
  unfold slope
  rw [h1,h2]
  field_simp [ne_of_gt (sub_pos.mpr h)]
  ring

lemma sl_energy (f : ℝ → ℝ) (d E : ℕ → ℝ) (n k : ℕ) {a b : ℝ} (h : a < b)
    (hlen : b-a ≤ (1/2 : ℝ)^k)
    (hd : ∀ (k : ℕ) (u v : ℝ), u < v → v-u ≤ (1/2 : ℝ)^k →
       |(f v + f u - 2*f (mid u v))/(v-u)| ≤ d k)
    (hE0 : ∀ k : ℕ, 0 ≤ E k) (hE : ∀ k : ℕ, E k = (d k)^2 + E (k+1)) :
    (∫ x in a..b, (sl f n a b x)^2) ≤ (b-a) * ((slope f a b)^2 + E k) := by
  induction n generalizing a b k with
  | zero =>
    simp only [sl, intervalIntegral.integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hE0 k)) (sub_pos.mpr h).le
  | succ n ih =>
    have h1 : a < mid a b := by dsimp [mid]; linarith
    have h2 : mid a b < b := by dsimp [mid]; linarith
    have h3 : mid a b-a = (b-a)/2 := by dsimp [mid]; ring
    have h4 : b-mid a b = (b-a)/2 := by dsimp [mid]; ring
    have hs1 : mid a b-a ≤ (1/2 : ℝ)^(k+1) := by rw [h3,pow_succ]; linarith
    have hs2 : b-mid a b ≤ (1/2 : ℝ)^(k+1) := by rw [h4,pow_succ]; linarith
    rw [sl_split (Φ := fun t : ℝ => t^2) (measurable_id.pow_const 2) n h1.le h2.le]
    have H := add_le_add (ih (k+1) h1 hs1) (ih (k+1) h2 hs2)
    rw [h3,h4] at H
    refine H.trans ?_
    have hsq := sq_le_sq.mpr ((hd k a b h hlen).trans (le_abs_self _))
    rw [hE k]
    calc
      _ = (b-a) * ((slope f a b)^2 + ((f b + f a - 2*f (mid a b))/(b-a))^2 + E (k+1)) := by
        have he := slope_energy f h
        linear_combination (b-a)/2 * he
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sub_pos.mpr h).le

lemma sl_approx (f : ℝ → ℝ) (n : ℕ) {a b e : ℝ} (h : a < b)
    (hosc : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, dist u v ≤ (b-a)*(1/2:ℝ)^n → |f u-f v| ≤ e) :
    ∀ x ∈ Icc a b, |f a + (∫ y in a..x, sl f n a b y) - f x| ≤ e := by
  induction n generalizing a b with
  | zero =>
    intro x hx
    have hb := sub_pos.mpr h
    have ha' := hosc a ⟨le_rfl,h.le⟩ x hx (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.1), pow_zero, mul_one]; linarith [hx.2])
    have hb' := hosc b ⟨h.le,le_rfl⟩ x hx (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2), pow_zero, mul_one]; linarith [hx.1])
    simp only [sl, intervalIntegral.integral_const, smul_eq_mul, slope]
    rw [show f a + (x-a)*((f b-f a)/(b-a))-f x =
      (b-x)/(b-a)*(f a-f x)+(x-a)/(b-a)*(f b-f x) by field_simp [hb.ne']; ring]
    have ha0 : 0 ≤ (b-x)/(b-a) := div_nonneg (sub_nonneg.mpr hx.2) hb.le
    have hb0 : 0 ≤ (x-a)/(b-a) := div_nonneg (sub_nonneg.mpr hx.1) hb.le
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0]
    refine (add_le_add (mul_le_mul_of_nonneg_left ha' ha0) (mul_le_mul_of_nonneg_left hb' hb0)).trans_eq ?_
    field_simp [hb.ne']
    ring
  | succ n ih =>
    intro x hx
    have h1 : a < mid a b := by dsimp [mid]; linarith
    have h2 : mid a b < b := by dsimp [mid]; linarith
    have h3 : (mid a b-a)*(1/2:ℝ)^n = (b-a)*(1/2:ℝ)^(n+1) := by rw [pow_succ]; dsimp [mid]; ring
    have h4 : (b-mid a b)*(1/2:ℝ)^n = (b-a)*(1/2:ℝ)^(n+1) := by rw [pow_succ]; dsimp [mid]; ring
    by_cases hx' : x ≤ mid a b
    · rw [show (∫ y in a..x, sl f (n+1) a b y) = (∫ y in a..x, id (sl f (n+1) a b y)) from rfl,
        sl_left f id n hx.1 hx']
      exact ih h1 (fun u hu v hv hd => hosc u ⟨hu.1,hu.2.trans h2.le⟩ v ⟨hv.1,hv.2.trans h2.le⟩ (h3 ▸ hd)) x ⟨hx.1,hx'⟩
    · have hx'' := le_of_not_ge hx'
      rw [show (∫ y in a..x, sl f (n+1) a b y) = (∫ y in a..x, id (sl f (n+1) a b y)) from rfl,
        sl_split measurable_id n h1.le hx'']
      change |f a+((∫ y in a..mid a b, sl f n a (mid a b) y)+ (∫ y in mid a b..x, sl f n (mid a b) b y))-f x| ≤ e
      rw [sl_total f n h1]
      rw [show f a+(f (mid a b)-f a+(∫ y in mid a b..x, sl f n (mid a b) b y)) =
        f (mid a b)+(∫ y in mid a b..x, sl f n (mid a b) b y) by ring]
      exact ih h2 (fun u hu v hv hd => hosc u ⟨h1.le.trans hu.1,hu.2⟩ v ⟨h1.le.trans hv.1,hv.2⟩ (h4 ▸ hd)) x ⟨hx'',hx.2⟩

lemma sl_lim {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (h : a < b) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, ∀ x ∈ uIcc a b, |f a + (∫ y in a..x, sl f n a b y) - f x| ≤ ε := by
  obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  have ht : Tendsto (fun n : ℕ => (b-a)*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (b-a)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  rw [uIcc_of_le h.le]
  refine ⟨n, sl_approx f n h ?_⟩
  intro u hu v hv hd
  have hlt := huc u hu v hv (hd.trans_lt hn)
  rw [Real.dist_eq] at hlt
  exact hlt.le

lemma measure_helper (u v : ℝ) : (volume.restrict (uIoc u v)).real univ = dist u v := by
  rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [Real.dist_eq, abs_sub_comm]

lemma sum_bound {φ : ℝ → ℝ} {a b M : ℝ} {P : ℕ × (ℕ → ℝ × ℝ)}
    (hP : P ∈ AbsolutelyContinuousOnInterval.disjWithin a b)
    (hφ : ∀ u v, IntervalIntegrable φ volume u v)
    (hsq : ∀ u v, IntervalIntegrable (fun x => (φ x)^2) volume u v)
    (he : (∫ x in uIoc a b, (φ x)^2) ≤ M) {t : ℝ} (ht : 0 < t) :
    (∑ i ∈ Finset.range P.1, |∫ x in (P.2 i).1..(P.2 i).2, φ x|) ≤
      t*M + (1/(4*t))*(∑ i ∈ Finset.range P.1, dist (P.2 i).1 (P.2 i).2) := by
  let S := Finset.range P.1
  let J := fun i => uIoc (P.2 i).1 (P.2 i).2
  have H : (∑ i ∈ S, ∫ x in J i, (φ x)^2) ≤ M := by
    have hdisj : (↑S : Set ℕ).PairwiseDisjoint J := hP.2
    rw [← integral_biUnion_finset S (fun _ _ => measurableSet_uIoc) hdisj
      (fun i _ => (intervalIntegrable_iff.mp (hsq (P.2 i).1 (P.2 i).2)))]
    refine le_trans (setIntegral_mono_set (intervalIntegrable_iff.mp (hsq a b))
        (Eventually.of_forall fun x => sq_nonneg (φ x)) ?_) he
    exact Eventually.of_forall (AbsolutelyContinuousOnInterval.biUnion_uIoc_subset_of_mem_disjWithin hP)
  calc
    _ ≤ ∑ i ∈ S, (t*(∫ x in J i, (φ x)^2) + (1/(4*t))*dist (P.2 i).1 (P.2 i).2) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [intervalIntegral.abs_intervalIntegral_eq, ← Real.norm_eq_abs]
      have h1 := intervalIntegrable_iff.mp (hφ (P.2 i).1 (P.2 i).2)
      have h2 := intervalIntegrable_iff.mp (hsq (P.2 i).1 (P.2 i).2)
      have h3 : Integrable (fun _ : ℝ => 1/(4*t)) (volume.restrict (J i)) :=
        (intervalIntegrable_iff.mp (continuous_const.intervalIntegrable _ _))
      have hb : ∀ x : ℝ, |φ x| ≤ t*(φ x)^2 + 1/(4*t) := by
        intro x
        rw [show t*(φ x)^2+1/(4*t) = (4*t*t*(φ x)^2+1)/(4*t) by field_simp [ht.ne']]
        apply (le_div_iff₀ (show 0 < 4*t by positivity)).mpr
        nlinarith [sq_nonneg (2*t*|φ x|-1), congrArg (fun z : ℝ => 4*t^2*z) (sq_abs (φ x))]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hm := integral_mono h1.norm ((h2.const_mul t).add h3) (fun x => by simpa [Real.norm_eq_abs] using hb x)
      simp only [Pi.add_apply] at hm
      rw [integral_add (h2.const_mul t) h3, integral_const_mul, integral_const, smul_eq_mul,
        measure_helper] at hm
      rw [mul_comm (1/(4*t))]
      exact hm
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left H ht.le) le_rfl

lemma ac_from_approx {f : ℝ → ℝ} {a b M : ℝ} (hM : 0 ≤ M)
    (φ : ℕ → ℝ → ℝ) (hφ : ∀ n u v, IntervalIntegrable (φ n) volume u v)
    (hsq : ∀ n u v, IntervalIntegrable (fun x => (φ n x)^2) volume u v)
    (he : ∀ n, (∫ x in uIoc a b, (φ n x)^2) ≤ M)
    (hlim : ∀ ε > 0, ∃ n, ∀ x ∈ uIcc a b, |f a + (∫ y in a..x, φ n y) - f x| ≤ ε) :
    AbsolutelyContinuousOnInterval f a b := by
  apply (absolutelyContinuousOnInterval_iff f a b).mpr
  intro ε hε
  let t := ε/(4*(M+1))
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨ε*t, by positivity, ?_⟩
  intro P hP hlen
  let η := ε/(8*((P.1 : ℝ)+1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨n,hn⟩ := hlim η hη
  have H := sum_bound hP (hφ n) (hsq n) (he n) ht
  have hsub : ∀ i ∈ Finset.range P.1, dist (f (P.2 i).1) (f (P.2 i).2) ≤
      |∫ x in (P.2 i).1..(P.2 i).2, φ n x| + 2*η := by
    intro i hi
    have hmem := hP.1 i hi
    let U := f a+(∫ y in a..(P.2 i).1, φ n y)-f (P.2 i).1
    let V := f a+(∫ y in a..(P.2 i).2, φ n y)-f (P.2 i).2
    have hu : |U| ≤ η := hn _ hmem.1
    have hv : |V| ≤ η := hn _ hmem.2
    have heq := intervalIntegral.integral_add_adjacent_intervals (hφ n a (P.2 i).1)
      (hφ n (P.2 i).1 (P.2 i).2)
    rw [Real.dist_eq, show f (P.2 i).1 - f (P.2 i).2 = V-U-(∫ x in (P.2 i).1..(P.2 i).2, φ n x) by
      dsimp [U,V]; rw [← heq]; ring]
    exact (abs_sub _ _).trans (by linarith [abs_sub V U])
  have hs := Finset.sum_le_sum hsub
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have hb1 : t*M ≤ ε/4 := by
    dsimp [t]
    have hp : 0 < 4*(M+1) := by positivity
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    field_simp
    nlinarith
  have hb2 : (1/(4*t))*(∑ i ∈ Finset.range P.1, dist (P.2 i).1 (P.2 i).2) < ε/4 := by
    rw [one_div, inv_mul_eq_div, div_lt_iff₀ (show 0 < 4*t by positivity)]
    exact hlen.trans_eq (by ring)
  have hb3 : (P.1 : ℝ)*(2*η) ≤ ε/4 := by
    dsimp [η]
    have hp : 0 < 8*((P.1:ℝ)+1) := by positivity
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    field_simp
    nlinarith
  linarith

def Z (f : ℝ → ℝ) (α C : ℝ) : Prop := ∀ x δ : ℝ, 0 < |δ| → |δ| < 1 →
    |f (x+δ)+ f (x-δ)-2*f x| ≤ C*(|δ| / (Real.log (1/|δ|))^α)

lemma mid_scale {f : ℝ → ℝ} {α C u v d : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hz : Z f α C)
    (huv : u < v) (hlen : (v-u)/2 < 1) (hd : 0 < d) (hdl : d ≤ Real.log (1/((v-u)/2))) :
    |(f v+f u-2*f (mid u v))/(v-u)| ≤ C/d^α := by
  have hδ : 0 < (v-u)/2 := by linarith
  have h := hz (mid u v) ((v-u)/2) (by simpa [abs_of_pos hδ]) (by simpa [abs_of_pos hδ])
  rw [show mid u v+(v-u)/2 = v by dsimp [mid]; ring,
    show mid u v-(v-u)/2 = u by dsimp [mid]; ring, abs_of_pos hδ] at h
  have hpow := Real.rpow_le_rpow hd.le hdl hα
  have h1 := div_le_div_of_nonneg_left (show 0 ≤ (v-u)/2 by positivity) (Real.rpow_pos_of_pos hd α) hpow
  rw [abs_div, abs_of_pos (sub_pos.mpr huv)]
  apply (div_le_iff₀ (sub_pos.mpr huv)).mpr
  refine h.trans ((mul_le_mul_of_nonneg_left h1 hC).trans ?_)
  have hn : d^α ≠ 0 := (Real.rpow_pos_of_pos hd α).ne'
  field_simp [hn]
  nlinarith [mul_nonneg hC (sub_nonneg.mpr huv.le)]

lemma mid_dyadic {f : ℝ → ℝ} {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hz : Z f α C)
    (k : ℕ) (u v : ℝ) (huv : u < v) (hlen : v-u ≤ (1/2:ℝ)^k) :
    |(f v+f u-2*f (mid u v))/(v-u)| ≤ C/(((k:ℝ)+1)*Real.log 2)^α := by
  have hδ : 0 < (v-u)/2 := by linarith
  have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
  have hlog : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hp : (v-u)/2 ≤ (1/2:ℝ)^(k+1) := by rw [pow_succ]; linarith
  have hp1 : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h := Real.log_le_log (show 0 < (2:ℝ)^(k+1) by positivity)
    ((le_div_iff₀ hδ).mpr (by
      calc
        (2:ℝ)^(k+1)*((v-u)/2) ≤ 2^(k+1)*(1/2)^(k+1) := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num))
  rw [Real.log_pow, Nat.cast_succ] at h
  exact mid_scale hα hC hz huv (by linarith) (mul_pos hk hlog) h

lemma sum_dyadic {α C : ℝ} (hα : (1/2:ℝ) < α) :
    Summable (fun k : ℕ => (C/(((k:ℝ)+1)*Real.log 2)^α)^2) := by
  have hlog : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hs := (Real.summable_one_div_nat_rpow.mpr (show 1 < 2*α by linarith))
  have hss := (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)^(2*α)) 1).mpr hs
  have he : (fun k : ℕ => (C/(((k:ℝ)+1)*Real.log 2)^α)^2) =
      (fun k : ℕ => ((C/(Real.log 2)^α)^2)*(1/((k+1:ℕ):ℝ)^(2*α))) := by
    funext k
    rw [Nat.cast_add, Nat.cast_one, Real.mul_rpow (by positivity : 0 ≤ (k:ℝ)+1) hlog.le,
      mul_comm (2:ℝ) α, Real.rpow_mul (by positivity : 0 ≤ (k:ℝ)+1)]
    norm_num [Real.rpow_natCast]
    have hp : 0 < ((k:ℝ)+1)^α := Real.rpow_pos_of_pos (by positivity) _
    have hq : 0 < (Real.log 2)^α := Real.rpow_pos_of_pos hlog _
    field_simp [hp.ne', hq.ne']
  rw [he]
  exact hss.mul_left _

lemma ac_zyg {f : ℝ → ℝ} {α C a b : ℝ} (hα : (1/2:ℝ) < α) (hC : 0 ≤ C)
    (hz : Z f α C) (hf : Continuous f) (hab : a < b) (hL : b-a ≤ 1) :
    AbsolutelyContinuousOnInterval f a b := by
  let d := fun k : ℕ => C/(((k:ℝ)+1)*Real.log 2)^α
  let E := fun k : ℕ => ∑' j : ℕ, (d (j+k))^2
  have hs : Summable (fun j : ℕ => (d j)^2) := sum_dyadic hα
  have hE0 (k : ℕ) : 0 ≤ E k := tsum_nonneg (fun _ => sq_nonneg _)
  have hE (k : ℕ) : E k = (d k)^2 + E (k+1) := by
    have h := ((summable_nat_add_iff (f := fun j => (d j)^2) k).mpr hs).tsum_eq_zero_add
    simpa [E, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  refine ac_from_approx (M := (b-a)*((slope f a b)^2+E 0)) (by positivity)
    (fun n => sl f n a b) (fun n u v => sl_int measurable_id n a b u v)
    (fun n u v => sl_int (measurable_id.pow_const 2) n a b u v) ?_ (sl_lim hf hab)
  intro n
  rw [uIoc_of_le hab.le, ← intervalIntegral.integral_of_le hab.le]
  exact sl_energy f d E n 0 hab (by simpa using hL) (mid_dyadic (by linarith) hC hz) hE0 hE

lemma mid_small {f : ℝ → ℝ} {a c α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hz : Z f α C)
    (hac : a < c) (hL : c-a < 1) {u v : ℝ} (hu : a ≤ u) (huv : u < v) (hv : v ≤ c) :
    |f v+f u-2*f (mid u v)| ≤ (C/(Real.log (1/(c-a)))^α)*(v-u) := by
  have hd : 0 < Real.log (1/(c-a)) := Real.log_pos ((lt_div_iff₀ (sub_pos.mpr hac)).mpr (by linarith))
  have hd' : Real.log (1/(c-a)) ≤ Real.log (1/((v-u)/2)) := by
    apply Real.log_le_log (by positivity : 0 < 1/(c-a))
    apply one_div_le_one_div_of_le (by linarith)
    linarith
  have h := mid_scale hα hC hz huv (by linarith) hd hd'
  rw [abs_div, abs_of_pos (sub_pos.mpr huv)] at h
  exact (div_le_iff₀ (sub_pos.mpr huv)).mp h

lemma midpoint_abs {g : ℝ → ℝ} {D a c : ℝ}
    (hm : ∀ u v, a ≤ u → u < v → v ≤ c → |g v + g u - 2*g (mid u v)| ≤ D*(v-u))
    {u v : ℝ} (hu : a ≤ u) (huv : u < v) (hv : v ≤ c) :
    2*|g (mid u v)| ≤ |g v + g u| + D*(v-u) := by
  have h := abs_sub (g v+g u) (g v+g u-2*g (mid u v))
  rw [show g v+g u-(g v+g u-2*g (mid u v)) = 2*g (mid u v) by ring,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  exact h.trans (add_le_add le_rfl (hm u v hu huv hv))

lemma sup_bound {g : ℝ → ℝ} {D a c : ℝ} (hac : a < c) (hD : 0 ≤ D)
    (hg : Continuous g) (ha : g a = 0) (hc : g c = 0)
    (hm : ∀ u v, a ≤ u → u < v → v ≤ c → |g v + g u - 2*g (mid u v)| ≤ D*(v-u)) :
    ∀ x ∈ Icc a c, |g x| ≤ D*(c-a) := by
  obtain ⟨m,hm',hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hac.le) hg.abs.continuousOn
  have bound : |g m| ≤ D*(c-a) := by
    rcases eq_or_lt_of_le hm'.1 with rfl | hma
    · simpa [ha] using mul_nonneg hD (sub_nonneg.mpr hac.le)
    rcases eq_or_lt_of_le hm'.2 with rfl | hmc
    · simpa [hc] using mul_nonneg hD (sub_nonneg.mpr hac.le)
    by_cases h : m ≤ mid a c
    · have hv : 2*m-a ≤ c := by dsimp [mid] at h; linarith
      have huv : a < 2*m-a := by linarith
      have hh := midpoint_abs hm le_rfl huv hv
      rw [show mid a (2*m-a) = m by dsimp [mid]; ring, ha, add_zero] at hh
      have hh' : |g (2*m-a)| ≤ |g m| := hmax (show 2*m-a ∈ Icc a c from ⟨huv.le,hv⟩)
      have hh'' := mul_le_mul_of_nonneg_left (sub_le_sub_right hv a) hD
      linarith
    · have hu : a ≤ 2*m-c := by dsimp [mid] at h; linarith [lt_of_not_ge h]
      have huv : 2*m-c < c := by linarith
      have hh := midpoint_abs hm hu huv le_rfl
      rw [show mid (2*m-c) c = m by dsimp [mid]; ring, hc, zero_add] at hh
      have hh' : |g (2*m-c)| ≤ |g m| := hmax (show 2*m-c ∈ Icc a c from ⟨hu,huv.le⟩)
      have hh'' := mul_le_mul_of_nonneg_left (sub_le_sub_left hu c) hD
      linarith
  exact fun x hx => (hmax hx).trans bound

lemma sqrt_bound {g : ℝ → ℝ} {D a c : ℝ} (hac : a < c) (hD : 0 ≤ D)
    (hg : Continuous g) (ha : g a = 0) (hc : g c = 0)
    (hm : ∀ u v, a ≤ u → u < v → v ≤ c → |g v + g u - 2*g (mid u v)| ≤ D*(v-u)) :
    ∀ x ∈ Icc a c, |g x| ≤ (4*D*Real.sqrt (c-a))*Real.sqrt (x-a) := by
  let B := 4*D*Real.sqrt (c-a)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let q := fun x : ℝ => |g x| - B*Real.sqrt (x-a)
  have hq : Continuous q := hg.abs.sub (continuous_const.mul ((continuous_id.sub continuous_const).sqrt))
  obtain ⟨m,hm',hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hac.le) hq.continuousOn
  have bound : q m ≤ 0 := by
    rcases eq_or_lt_of_le hm'.1 with rfl | hma
    · simp [q,ha]
    by_cases h : m ≤ mid a c
    · have hv : 2*m-a ≤ c := by dsimp [mid] at h; linarith
      have huv : a < 2*m-a := by linarith
      have hh := midpoint_abs hm le_rfl huv hv
      rw [show mid a (2*m-a) = m by dsimp [mid]; ring, ha, add_zero] at hh
      have hh' := hmax (show 2*m-a ∈ Icc a c from ⟨huv.le,hv⟩)
      change |g (2*m-a)| - B*Real.sqrt (2*m-a-a) ≤ |g m| - B*Real.sqrt (m-a) at hh'
      have hs2 : Real.sqrt 2 ≤ 3/2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hs : Real.sqrt (2*m-a-a) ≤ (3/2)*Real.sqrt (m-a) := by
        rw [show 2*m-a-a = 2*(m-a) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg _)
      have hsm := mul_le_mul_of_nonneg_left hs hB
      have hr : m-a ≤ Real.sqrt (c-a)*Real.sqrt (m-a) := by
        calc
          m-a = Real.sqrt (m-a)*Real.sqrt (m-a) := by rw [← pow_two, Real.sq_sqrt (sub_nonneg.mpr hma.le)]
          _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hm'.2])) (Real.sqrt_nonneg _)
      have hr' := mul_le_mul_of_nonneg_left hr hD
      change |g m| - B*Real.sqrt (m-a) ≤ 0
      dsimp [B] at hsm ⊢
      linarith
    · have hs : Real.sqrt (c-a)/2 ≤ Real.sqrt (m-a) := by
        have hf := Real.sqrt_le_sqrt (show (1/4 : ℝ)*(c-a) ≤ m-a by dsimp [mid] at h; linarith [lt_of_not_ge h])
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/4), show Real.sqrt (1/4 : ℝ) = 1/2 by
          rw [show (1/4 : ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq_eq_abs]; norm_num] at hf
        linarith
      have hmB := mul_le_mul_of_nonneg_left hs hB
      have hh := sup_bound hac hD hg ha hc hm m hm'
      have he : B*(Real.sqrt (c-a)/2) = 2*D*(c-a) := by
        dsimp [B]
        rw [show 4*D*Real.sqrt (c-a)*(Real.sqrt (c-a)/2) = 2*D*(Real.sqrt (c-a))^2 by ring,
          Real.sq_sqrt (sub_nonneg.mpr hac.le)]
      rw [he] at hmB
      change |g m| - B*Real.sqrt (m-a) ≤ 0
      linarith [mul_nonneg hD (sub_nonneg.mpr hac.le)]
  intro x hx
  exact sub_nonpos.mp ((hmax hx).trans bound)

lemma sqrt_bound_right {g : ℝ → ℝ} {D a c : ℝ} (hac : a < c) (hD : 0 ≤ D)
    (hg : Continuous g) (ha : g a = 0) (hc : g c = 0)
    (hm : ∀ u v, a ≤ u → u < v → v ≤ c → |g v + g u - 2*g (mid u v)| ≤ D*(v-u)) :
    ∀ x ∈ Icc a c, |g x| ≤ (4*D*Real.sqrt (c-a))*Real.sqrt (c-x) := by
  let r := fun x : ℝ => a+c-x
  have hmc : ∀ u v, a ≤ u → u < v → v ≤ c → |g (r v) + g (r u) - 2*g (r (mid u v))| ≤ D*(v-u) := by
    intro u v hu huv hv
    have h := hm (r v) (r u) (by dsimp [r]; linarith) (by dsimp [r]; linarith) (by dsimp [r]; linarith)
    rw [show mid (r v) (r u) = r (mid u v) by dsimp [r,mid]; ring,
      show r u-r v = v-u by dsimp [r]; ring, add_comm (g (r u))] at h
    exact h
  intro x hx
  have h := sqrt_bound (g := g ∘ r) hac hD (hg.comp (by dsimp [r]; fun_prop))
    (by simpa [r, show a+c-a=c by ring] using hc)
    (by simpa [r, show a+c-c=a by ring] using ha) hmc (r x) ⟨by dsimp [r]; linarith [hx.2], by dsimp [r]; linarith [hx.1]⟩
  simpa [r, show a+c-(a+c-x)=x by ring, show a+c-x-a=c-x by ring] using h

lemma affine_ac (s t a b : ℝ) : AbsolutelyContinuousOnInterval (fun x => s*x+t) a b := by
  have h : LipschitzWith ⟨|s|,abs_nonneg s⟩ (fun x : ℝ => s*x+t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, show s*x+t-(s*y+t)=s*(x-y) by ring, abs_mul]
    rfl
  exact h.lipschitzOnWith.absolutelyContinuousOnInterval

lemma ibp {f : ℝ → ℝ} {u v : ℝ} (hf : AbsolutelyContinuousOnInterval f u v) (s t : ℝ) :
    (∫ y in u..v, deriv f y * (s*y+t)) = f v*(s*v+t)-f u*(s*u+t) - (∫ y in u..v, f y*s) := by
  have hw : ∀ y : ℝ, HasDerivAt (fun z : ℝ => s*z+t) s y := by
    intro y
    simpa using (((hasDerivAt_id y).const_mul s).add_const t)
  have hprod := (hf.mul (affine_ac s t u v)).integral_deriv_eq_sub
  have h1 := hf.intervalIntegrable_deriv.mul_continuousOn (f := deriv f) (g := fun x => s*x+t) (by fun_prop)
  have h2 : IntervalIntegrable (fun y => f y*s) volume u v := (hf.continuousOn.mul continuousOn_const).intervalIntegrable
  have hEq : (∫ y in u..v, deriv (fun z => f z*(s*z+t)) y) =
      (∫ y in u..v, deriv f y*(s*y+t)+f y*s) := by
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [ae_restrict_of_ae hf.ae_differentiableAt,
      ae_restrict_mem (μ := volume) (s := uIoc u v) measurableSet_uIoc] with y hy hym
    exact ((hy (uIoc_subset_uIcc hym)).hasDerivAt.mul (hw y)).deriv
  change (∫ y in u..v, deriv (fun z => f z*(s*z+t)) y) = _ at hprod
  rw [hEq, intervalIntegral.integral_add h1 h2] at hprod
  change _ = f v*(s*v+t)-f u*(s*u+t) at hprod
  linarith

noncomputable def leftW (f : ℝ → ℝ) (a x : ℝ) := ∫ y in a..x, deriv f y * (y-a)/(x-a)^2
noncomputable def rightW (f : ℝ → ℝ) (c x : ℝ) := ∫ y in x..c, deriv f y * (c-y)/(c-x)^2

lemma left_formula {f : ℝ → ℝ} {a x : ℝ} (hf : AbsolutelyContinuousOnInterval f a x) :
    leftW f a x = (f x*(x-a) - ∫ y in a..x, f y)/(x-a)^2 := by
  unfold leftW
  rw [intervalIntegral.integral_div]
  congr 1
  simpa [sub_eq_add_neg] using ibp hf 1 (-a)

lemma right_formula {f : ℝ → ℝ} {c x : ℝ} (hf : AbsolutelyContinuousOnInterval f x c) :
    rightW f c x = ((∫ y in x..c, f y)-f x*(c-x))/(c-x)^2 := by
  unfold rightW
  rw [intervalIntegral.integral_div]
  congr 1
  have h := ibp hf (-1) c
  simp only [neg_one_mul, neg_add_eq_sub, sub_self, mul_zero, zero_sub, mul_neg, mul_one,
    intervalIntegral.integral_neg, sub_neg_eq_add] at h
  rw [h]

lemma affine_shift {f : ℝ → ℝ} {a c x : ℝ} (hx : x ∈ Ioo a c) (hf : AbsolutelyContinuousOnInterval f a c)
    (s t : ℝ) : leftW f a x - rightW f c x =
      leftW (fun y => f y-(s*y+t)) a x - rightW (fun y => f y-(s*y+t)) c x := by
  let g := fun y => f y-(s*y+t)
  let l := fun y : ℝ => s*y+t
  have hg : AbsolutelyContinuousOnInterval g a c := hf.fun_sub (affine_ac s t a c)
  have hsl : uIcc a x ⊆ uIcc a c := by rw [uIcc_of_le hx.1.le,uIcc_of_le (hx.1.trans hx.2).le]; exact Icc_subset_Icc le_rfl hx.2.le
  have hsr : uIcc x c ⊆ uIcc a c := by rw [uIcc_of_le hx.2.le,uIcc_of_le (hx.1.trans hx.2).le]; exact Icc_subset_Icc hx.1.le le_rfl
  have hl : Continuous l := by dsimp [l]; fun_prop
  have hl_int (u v : ℝ) : (∫ y in u..v, l y) = s*(v^2-u^2)/2+t*(v-u) := by
    unfold l
    have h : Continuous (fun y : ℝ => s*y) := by fun_prop
    rw [intervalIntegral.integral_add (h.intervalIntegrable u v)
      (continuous_const.intervalIntegrable u v), intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hsplit (u v : ℝ) (hsub : uIcc u v ⊆ uIcc a c) :
      (∫ y in u..v, g y) = (∫ y in u..v, f y) - (∫ y in u..v, l y) :=
    intervalIntegral.integral_sub ((hf.mono hsub).continuousOn.intervalIntegrable) (hl.intervalIntegrable u v)
  change _ = leftW g a x - rightW g c x
  rw [left_formula (hf.mono hsl), right_formula (hf.mono hsr), left_formula (hg.mono hsl),
    right_formula (hg.mono hsr), hsplit a x hsl, hsplit x c hsr, hl_int, hl_int]
  dsimp [g]
  field_simp [ne_of_gt (sub_pos.mpr hx.1), ne_of_gt (sub_pos.mpr hx.2)]
  ring

lemma integral_abs_bound {f : ℝ → ℝ} {a b M : ℝ} (h : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hb : ∀ y ∈ Icc a b, |f y| ≤ M) :
    |∫ y in a..b, f y| ≤ (b-a)*M := by
  apply (intervalIntegral.abs_integral_le_integral_abs h).trans
  rw [← show (∫ _ in a..b, M) = (b-a)*M by simp [smul_eq_mul]]
  apply intervalIntegral.integral_mono_on h hf.abs (continuous_const.intervalIntegrable _ _)
  exact hb

lemma weighted_bound {g : ℝ → ℝ} {a c B : ℝ} (hB : 0 ≤ B) (hf : AbsolutelyContinuousOnInterval g a c)
    (hL : ∀ x ∈ Icc a c, |g x| ≤ B*Real.sqrt (x-a))
    (hR : ∀ x ∈ Icc a c, |g x| ≤ B*Real.sqrt (c-x)) (x : ℝ) (hx : x ∈ Ioo a c) :
    |leftW g a x - rightW g c x| ≤ 2*B*((x-a)^(- (1/2 : ℝ)) + (c-x)^(- (1/2 : ℝ))) := by
  have hl : a ≤ x := hx.1.le
  have hr : x ≤ c := hx.2.le
  have hc : a ≤ c := hl.trans hr
  have hsl : uIcc a x ⊆ uIcc a c := by rw [uIcc_of_le hl,uIcc_of_le hc]; exact Icc_subset_Icc le_rfl hr
  have hsr : uIcc x c ⊆ uIcc a c := by rw [uIcc_of_le hr,uIcc_of_le hc]; exact Icc_subset_Icc hl le_rfl
  have hlb := integral_abs_bound hl (hf.mono hsl).continuousOn.intervalIntegrable
    (M := B*Real.sqrt (x-a)) (fun y hy => (hL y ⟨hy.1,hy.2.trans hr⟩).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_right hy.2 _)) hB))
  have hrb := integral_abs_bound hr (hf.mono hsr).continuousOn.intervalIntegrable
    (M := B*Real.sqrt (c-x)) (fun y hy => (hR y ⟨hl.trans hy.1,hy.2⟩).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left hy.1 _)) hB))
  have hpower (z : ℝ) (hz : 0 < z) : (z*(B*Real.sqrt z)+z*(B*Real.sqrt z))/z^2 = 2*B*z^(-(1/2:ℝ)) := by
    rw [Real.rpow_neg hz.le, ← Real.sqrt_eq_rpow]
    field_simp [hz.ne', (Real.sqrt_pos.2 hz).ne']
    linear_combination 2*B*(Real.sq_sqrt hz.le)
  have leL : |leftW g a x| ≤ 2*B*(x-a)^(-(1/2:ℝ)) := by
    rw [left_formula (hf.mono hsl), abs_div, abs_pow, abs_of_nonneg (sub_nonneg.mpr hl), ← hpower _ (sub_pos.mpr hx.1)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hl), mul_comm |g x|]
    exact add_le_add (mul_le_mul_of_nonneg_left (hL x ⟨hl,hr⟩) (sub_nonneg.mpr hl)) hlb
  have leR : |rightW g c x| ≤ 2*B*(c-x)^(-(1/2:ℝ)) := by
    rw [right_formula (hf.mono hsr), abs_div, abs_pow, abs_of_nonneg (sub_nonneg.mpr hr), ← hpower _ (sub_pos.mpr hx.2)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr), mul_comm |g x|, add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (hR x ⟨hl,hr⟩) (sub_nonneg.mpr hr)) hrb
  exact (abs_sub _ _).trans (by rw [mul_add]; exact add_le_add leL leR)

lemma weighted_meas {f : ℝ → ℝ} {a c : ℝ} (hac : a < c) (hf : AbsolutelyContinuousOnInterval f a c) :
    AEStronglyMeasurable (fun x => |leftW f a x-rightW f c x|) (volume.restrict (Ioo a c)) := by
  have hsub : Ioo a c ⊆ uIcc a c := by rw [uIcc_of_le hac.le]; exact Ioo_subset_Icc_self
  have hcon := hf.continuousOn.mono hsub
  have hfint : IntegrableOn f (uIcc a c) volume := hf.continuousOn.integrableOn_uIcc
  have h₁ := (intervalIntegral.continuousOn_primitive_interval hfint).mono hsub
  have h₂ := (intervalIntegral.continuousOn_primitive_interval_left hfint).mono hsub
  have hcL : ContinuousOn (leftW f a) (Ioo a c) := by
    apply ContinuousOn.congr _ (fun x (hx : x ∈ Ioo a c) => left_formula (hf.mono (by
      rw [uIcc_of_le hx.1.le, uIcc_of_le hac.le]; exact Icc_subset_Icc le_rfl hx.2.le)))
    exact ((hcon.mul (by fun_prop : ContinuousOn (fun x : ℝ => x-a) _)).sub h₁).div
      (by fun_prop) (fun x hx => pow_ne_zero _ (sub_pos.mpr hx.1).ne')
  have hcR : ContinuousOn (rightW f c) (Ioo a c) := by
    apply ContinuousOn.congr _ (fun x (hx : x ∈ Ioo a c) => right_formula (hf.mono (by
      rw [uIcc_of_le hx.2.le, uIcc_of_le hac.le]; exact Icc_subset_Icc hx.1.le le_rfl)))
    exact (h₂.sub (hcon.mul (by fun_prop : ContinuousOn (fun x : ℝ => c-x) _))).div
      (by fun_prop) (fun x hx => pow_ne_zero _ (sub_pos.mpr hx.2).ne')
  exact (hcL.sub hcR).abs.aestronglyMeasurable measurableSet_Ioo

lemma weighted_integral {f : ℝ → ℝ} {a c B : ℝ} (hac : a < c)
    (hf : AbsolutelyContinuousOnInterval f a c)
    (hb : ∀ x ∈ Ioo a c,
      |leftW f a x-rightW f c x| ≤ 2*B*((x-a)^(-(1/2:ℝ))+(c-x)^(-(1/2:ℝ)))) :
    (∫ x in a..c, |leftW f a x-rightW f c x|) ≤ 8*B*Real.sqrt (c-a) := by
  let p := fun z : ℝ => z^(-(1/2:ℝ))
  have hp : IntervalIntegrable p volume 0 (c-a) := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hl : IntervalIntegrable (fun x => p (x-a)) volume a c := by
    have h := hp.comp_add_right (-a)
    simpa [show c-a - -a = c by ring, sub_eq_add_neg] using h
  have hr : IntervalIntegrable (fun x => p (c-x)) volume a c := by
    have h := hp.symm.comp_sub_left c
    simpa [show c-(c-a)=a by ring] using h
  have hi : (∫ x in 0..c-a, p x) = 2*Real.sqrt (c-a) := by
    unfold p
    rw [integral_rpow (Or.inl (by norm_num)), show -(1/2:ℝ)+1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    simp [div_eq_mul_inv, mul_comm]
  calc
    _ ≤ ∫ x in a..c, 2*B*(p (x-a)+p (c-x)) := by
      rw [intervalIntegral.integral_of_le hac.le, intervalIntegral.integral_of_le hac.le, ← restrict_Ioo_eq_restrict_Ioc]
      have H : Integrable (fun x => 2*B*(p (x-a)+p (c-x))) (volume.restrict (Ioo a c)) := by
        rw [restrict_Ioo_eq_restrict_Ioc]
        exact ((hl.add hr).const_mul (2*B)).1
      have Hle : (fun x => |leftW f a x-rightW f c x|) ≤ᵐ[volume.restrict (Ioo a c)]
          (fun x => 2*B*(p (x-a)+p (c-x))) :=
        (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hb)
      have Hint : Integrable (fun x => |leftW f a x-rightW f c x|) (volume.restrict (Ioo a c)) := by
        apply H.mono' (weighted_meas hac hf)
        filter_upwards [Hle] with x hx
        simpa only [Real.norm_eq_abs, abs_abs] using hx
      exact integral_mono_ae Hint H Hle
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hl hr,
        intervalIntegral.integral_comp_sub_right, intervalIntegral.integral_comp_sub_left,
        sub_self, sub_self, hi]
      ring

end OMA.Zyg

open OMA.Zyg

theorem OMA.solution : type_of% @OMA.S_mo_162982.main := by
  intro f α hα hf hC
  obtain ⟨C,hC,hz⟩ := hC
  change Z f α C at hz
  refine ⟨32*C, by positivity, ?_⟩
  intro a c hac hL
  have hac' : a < c := sub_pos.mp hac
  have hfa := ac_zyg hα hC hz hf hac' hL.le
  let s := OMA.Zyg.slope f a c
  let t := f a-s*a
  let g := fun x => f x-(s*x+t)
  have hgc : Continuous g := hf.sub (by fun_prop)
  have hg := hfa.fun_sub (affine_ac s t a c)
  have ha : g a = 0 := by dsimp [g,t]; ring
  have hc : g c = 0 := by
    dsimp [g,t,s,OMA.Zyg.slope]
    field_simp [hac.ne']
    ring
  let D := C/(Real.log (1/(c-a)))^α
  have hD : 0 ≤ D := by
    have hl : 0 < Real.log (1/(c-a)) := Real.log_pos ((lt_div_iff₀ hac).mpr (by linarith))
    dsimp [D]
    positivity
  have hm : ∀ u v, a ≤ u → u < v → v ≤ c → |g v+g u-2*g (mid u v)| ≤ D*(v-u) := by
    intro u v hu huv hv
    rw [show g v+g u-2*g (mid u v) = f v+f u-2*f (mid u v) by dsimp [g,mid]; ring]
    exact mid_small (by linarith) hC hz hac' hL hu huv hv
  let B := 4*D*Real.sqrt (c-a)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb := weighted_bound hB hg (sqrt_bound hac' hD hgc ha hc hm) (sqrt_bound_right hac' hD hgc ha hc hm)
  have H := weighted_integral hac' hfa (B := B) (fun x hx => by
    rw [affine_shift hx hfa s t]
    exact hb x hx)
  change (∫ x in a..c, |leftW f a x-rightW f c x|) ≤ _
  refine H.trans_eq ?_
  dsimp [B,D]
  rw [show ∀ z : ℝ, 8*(4*(C/z)*Real.sqrt (c-a))*Real.sqrt (c-a) =
    32*C*(c-a)/z by intro z; ring_nf; rw [Real.sq_sqrt hac.le]; ring]
  ring