import OMAStatements.S_mo_143589

namespace OMA.S_mo_143589
open Set MeasureTheory ProbabilityTheory Filter Polynomial
open scoped Topology

section
open Finset

noncomputable def cf (w : ℝ) (j : ℕ) : ℝ := (∏ i ∈ range j, (w + i)) / j.factorial
noncomputable def bt (r : ℕ) (w p : ℝ) : ℝ := (1-p)^w * ∑ j ∈ range r, cf w j * p^j
noncomputable def pt (r : ℕ) (x : ℝ) : ℝ := Real.exp (-x) * ∑ j ∈ range r, x^j / j.factorial

lemma cf_pos {w : ℝ} (hw : 0 < w) (j : ℕ) : 0 < cf w j := by
  unfold cf
  exact div_pos (prod_pos (fun i hi => by positivity)) (by positivity)

lemma cf_succ (w : ℝ) (j : ℕ) : cf w (j+1) * ((j : ℝ)+1) = cf w j * (w + j) := by
  simp only [cf, prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hn : (j.factorial : ℝ) ≠ 0 := by positivity
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma bt_der (k : ℕ) (w p : ℝ) (hp : p < 1) :
    HasDerivAt (bt (k+1) w) (-(cf w k * (w+k)) * p^k * (1-p)^(w-1)) p := by
  have hbase : 0 < 1-p := sub_pos.mpr hp
  have h := ((hasDerivAt_id p).const_sub 1).rpow_const (p := w) (Or.inl hbase.ne')
  have hpow : (1-p)^w = (1-p)^(w-1) * (1-p) := by
    conv_lhs => rw [show w = (w-1)+1 by ring, Real.rpow_add hbase, Real.rpow_one]
  induction k with
  | zero =>
    have he : bt 1 w = fun y => (1-y)^w := by ext; simp [bt, cf]
    rw [he]
    simpa [cf] using h
  | succ k ih =>
    have ht := h.mul (((hasDerivAt_id p).pow (k+1)).const_mul (cf w (k+1)))
    have he : bt (k+1+1) w = bt (k+1) w + (fun y => (1-id y)^w) * (fun y => cf w (k+1) * (id^(k+1)) y) := by
      funext q
      simp only [bt, id_eq, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, sum_range_succ (n := k+1), mul_add]
    rw [he]
    refine HasDerivAt.congr_deriv (ih.add ht) ?_
    simp only [id_eq, Pi.pow_apply, hpow, pow_succ, Nat.cast_succ, Nat.add_sub_cancel, mul_one]
    have hc := cf_succ w k
    linear_combination (p^k * (1-p)^(w-1)) * hc

lemma pt_der (k : ℕ) (x : ℝ) : HasDerivAt (pt (k+1)) (-(x^k / k.factorial) * Real.exp (-x)) x := by
  have h := (hasDerivAt_id x).neg.exp
  induction k with
  | zero =>
    have he : pt 1 = fun y => Real.exp (-y) := by ext; simp [pt]
    rw [he]
    simpa using h
  | succ k ih =>
    have ht := h.mul (((hasDerivAt_id x).pow (k+1)).div_const ((k+1).factorial : ℝ))
    have he : pt (k+1+1) = pt (k+1) + (fun y => Real.exp ((-id) y)) * (fun y => (id^(k+1)) y / ((k+1).factorial : ℝ)) := by
      funext q
      simp only [pt, id_eq, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, sum_range_succ (n := k+1), mul_add]
    rw [he]
    refine HasDerivAt.congr_deriv (ih.add ht) ?_
    simp only [Pi.neg_apply, Pi.pow_apply, id_eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_sub_cancel, mul_one]
    have hn : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

lemma bt_zero (k : ℕ) (w : ℝ) : bt (k+1) w 0 = 1 := by
  simp only [bt, sub_zero, Real.one_rpow, one_mul]
  rw [sum_eq_single 0]
  · simp [cf]
  · intro j hj hne
    simp [zero_pow hne]
  · simp

lemma pt_zero (k : ℕ) : pt (k+1) 0 = 1 := by
  simp only [pt, neg_zero, Real.exp_zero, one_mul]
  rw [sum_eq_single 0]
  · simp
  · intro j hj hne
    simp [zero_pow hne]
  · simp

lemma pt_pos (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < pt (k+1) x := by
  apply mul_pos (Real.exp_pos _)
  apply sum_pos' (fun i hi => by positivity)
  exact ⟨0, by simp, by simp⟩

lemma pt_lt_one (k : ℕ) {x : ℝ} (hx : 0 < x) : pt (k+1) x < 1 := by
  rw [← pt_zero k]
  apply strictAntiOn_of_deriv_neg (convex_Ici (0 : ℝ)) (fun y _ => (pt_der k y).continuousAt.continuousWithinAt) ?_ (by simp) hx.le hx
  intro y hy
  rw [interior_Ici, Set.mem_Ioi] at hy
  rw [(pt_der k y).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (Real.exp_pos _)

lemma bt_cont (r : ℕ) {w : ℝ} (hw : 0 < w) : Continuous (bt r w) := by
  unfold bt cf
  apply Continuous.mul
  · exact (continuous_const.sub continuous_id).rpow_const fun x => Or.inr hw.le
  · fun_prop

lemma bt_anti (k : ℕ) {w : ℝ} (hw : 0 < w) : StrictAntiOn (bt (k+1) w) (Set.Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1) (bt_cont _ hw).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(bt_der k w x hx.2).deriv]
  have hc := cf_pos hw k
  have h1 : 0 < x := hx.1
  have h2 : 0 < 1-x := sub_pos.mpr hx.2
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)) (Real.rpow_pos_of_pos h2 _)

lemma beta_tail (k : ℕ) {w p : ℝ} (hw : 0 < w) (hp : 0 ≤ p) (hp' : p < 1) :
    (∫ x in 0..p, betaPDFReal (↑(k+1 : ℕ)) w x) = 1 - bt (k+1) w p := by
  have hg : ∀ j : ℕ, Real.Gamma (w+j) = (∏ i ∈ range j, (w+i)) * Real.Gamma w := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity : w + (j : ℝ) ≠ 0), ih, prod_range_succ]
      ring
  have hb : 1 / beta ((k+1 : ℕ) : ℝ) w = cf w k * (w+k) := by
    rw [beta, add_comm ((k+1 : ℕ) : ℝ), hg (k+1), prod_range_succ, cf, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
    have hG := (Real.Gamma_pos_of_pos hw).ne'
    have hF : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hr : ((k+1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
  let f := fun x : ℝ => (cf w k * (w+k)) * x^k * (1-x)^(w-1)
  have hc : ContinuousOn f (uIcc 0 p) := by
    apply (continuous_const.mul (continuous_id.pow k)).continuousOn.mul
    apply (continuous_const.sub continuous_id).continuousOn.rpow_const
    intro x hx
    rw [uIcc_of_le hp] at hx
    exact Or.inl (sub_pos.mpr (hx.2.trans_lt hp')).ne'
  have hd : ∀ x ∈ uIcc 0 p, HasDerivAt (fun x => 1 - bt (k+1) w x) (f x) x := by
    intro x hx
    rw [uIcc_of_le hp] at hx
    simpa [f] using (bt_der k w x (hx.2.trans_lt hp')).const_sub 1
  calc
    _ = ∫ x in 0..p, f x := by
      apply intervalIntegral.integral_congr_Ioo_of_le hp
      intro x hx
      rw [betaPDFReal, if_pos ⟨hx.1,hx.2.trans hp'⟩, hb, hr, Real.rpow_natCast]
    _ = _ := by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, bt_zero, sub_self, sub_zero]

lemma gamma_tail (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : (∫ y in 0..x, gammaPDFReal (↑(k+1 : ℕ)) 1 y) = 1 - pt (k+1) x := by
  have hr : ((k+1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
  let f := fun y : ℝ => y^k / (k.factorial : ℝ) * Real.exp (-y)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hd : ∀ y ∈ uIcc 0 x, HasDerivAt (fun y => 1 - pt (k+1) y) (f y) y := by
    intro y hy
    simpa [f] using (pt_der k y).const_sub 1
  calc
    _ = ∫ y in 0..x, f y := by
      apply intervalIntegral.integral_congr_Ioo_of_le hx
      intro y hy
      rw [gammaPDFReal, if_pos hy.1.le, hr, Real.rpow_natCast]
      simp [f, Nat.cast_succ, Real.Gamma_nat_eq_factorial, div_eq_mul_inv, mul_comm]
    _ = _ := by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 x), pt_zero, sub_self, sub_zero]

noncomputable def bm (n : ℕ) (p : ℝ) (j : ℕ) : ℝ := (n.choose j : ℝ) * p^j * (1-p)^(n-j)

lemma bin_diag (k : ℕ) (p : ℝ) : binomialCDF k k p = 1 := by
  calc
    binomialCDF k k p = (p+(1-p))^k := by
      unfold binomialCDF
      rw [add_pow]
      apply sum_congr rfl
      intro i hi
      ring
    _ = 1 := by simp

lemma bm_step (n j : ℕ) {p : ℝ} (hj : j ≤ n) : bm (n+1) p (j+1) = (1-p)*bm n p (j+1) + p*bm n p j := by
  have hs : n+1-(j+1) = n-j := by omega
  rw [bm, bm, bm, Nat.choose_succ_succ, Nat.cast_add, hs]
  by_cases h : j < n
  · have he : n-j = (n-(j+1))+1 := by omega
    conv_lhs => rw [he, pow_succ (1-p)]
    conv_rhs => arg 2; rw [he, pow_succ (1-p)]
    ring
  · have he : n.choose (j+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [he, Nat.cast_zero]
    ring

lemma bin_step (n k : ℕ) (hk : k ≤ n) (p : ℝ) :
    binomialCDF (n+1) (k+1) p = binomialCDF n k p + (1-p)*bm n p (k+1) := by
  change (∑ i ∈ range (k+1+1), bm (n+1) p i) = (∑ i ∈ range (k+1), bm n p i) + _
  rw [sum_range_succ']
  have he : (∑ i ∈ range (k+1), bm (n+1) p (i+1)) = ∑ i ∈ range (k+1), ((1-p)*bm n p (i+1) + p*bm n p i) := by
    apply sum_congr rfl
    intro i hi
    exact bm_step n i ((Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hk)
  rw [he, sum_add_distrib, ← mul_sum, ← mul_sum]
  have hsr := sum_range_succ' (f := bm n p) (n := k+1)
  rw [sum_range_succ (n := k+1)] at hsr
  have hz : bm (n+1) p 0 = (1-p) * bm n p 0 := by simp [bm, pow_succ, mul_comm]
  rw [hz]
  linear_combination -(1-p)*hsr

lemma cf_nat (w j : ℕ) : cf (w : ℝ) j = ((w+j-1).choose j : ℝ) := by
  have he : ∀ t : ℕ, ((w.ascFactorial t : ℕ) : ℝ) = ∏ i ∈ range t, ((w : ℝ) + i) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.ascFactorial_succ, Nat.cast_mul, ih, prod_range_succ, Nat.cast_add, mul_comm]
  unfold cf
  rw [← he, Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul]
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma bin_tail (w k : ℕ) (hw : 0 < w) (p : ℝ) : binomialCDF (w+k) k p = bt (k+1) (w : ℝ) p := by
  induction k with
  | zero => simp [binomialCDF, bt, cf, Real.rpow_natCast]
  | succ k ih =>
    have hh : k ≤ w+k := by omega
    rw [show w+(k+1) = (w+k)+1 by omega, bin_step (w+k) k hh p, ih]
    conv_rhs => rw [bt, sum_range_succ (n := k+1), mul_add]
    unfold bt
    congr 1
    have hsub : w+k-(k+1)+1 = w := by omega
    have he : w+(k+1)-1 = w+k := by omega
    have hpw : (1-p)^w = (1-p)^(w+k-(k+1))*(1-p) := by conv_lhs => rw [← hsub,pow_succ]
    rw [bm, cf_nat w (k+1), he, Real.rpow_natCast, hpw]
    ring

lemma bin_anti {r n : ℕ} (hn : r < n) : StrictAntiOn (binomialCDF n r) (Set.Icc 0 1) := by
  have h : binomialCDF n r = bt (r+1) (↑(n-r : ℕ)) := by
    funext p
    simpa only [Nat.sub_add_cancel hn.le] using bin_tail (n-r) r (Nat.sub_pos_of_lt hn) p
  rw [h]
  exact bt_anti r (by exact_mod_cast Nat.sub_pos_of_lt hn)

end
open Finset (range)

lemma ceil_cell {a d p : ℝ} (hp : 0 < p) (j : ℕ) :
    ⌈a/p-d⌉ = (j : ℤ) ↔ ((j:ℝ)+d-1)*p < a ∧ a ≤ ((j:ℝ)+d)*p := by
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  constructor
  · intro h
    exact ⟨(lt_div_iff₀ hp).mp (by linarith [h.1]), (div_le_iff₀ hp).mp (by linarith [h.2])⟩
  · intro h
    exact ⟨by linarith [(lt_div_iff₀ hp).mpr h.1], by linarith [(div_le_iff₀ hp).mpr h.2]⟩

lemma bound_at {f : ℝ → ℝ} {l u c : ℝ} (hlu : l < u) (hc : ContinuousAt f u)
    (h : ∀ p ∈ Ioo l u, c < f p) : c ≤ f u := by
  by_contra! hb
  obtain ⟨e, he, hs⟩ := Metric.mem_nhds_iff.mp (hc.eventually_lt continuousAt_const hb)
  obtain ⟨p,hp,hpu⟩ := exists_between (max_lt hlu (by linarith : u-e < u))
  exact (h p ⟨(le_max_left _ _).trans_lt hp,hpu⟩).not_gt (hs (by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hpu.le)]
    linarith [(le_max_right l (u-e)).trans_lt hp]))

lemma cell_eq {a m : ℝ} (ha : 0 < a) (hm : a < m) :
    let l := a/m
    let u := if m-1 ≤ a then 1 else a/(m-1)
    0 < l ∧ l < u ∧ u ≤ 1 ∧
      ∀ p : ℝ, (p ∈ Ioo 0 1 ∧ (m-1)*p < a ∧ a ≤ m*p) ↔ l ≤ p ∧ p < u := by
  dsimp only
  have hm0 := ha.trans hm
  have hl : 0 < a/m := div_pos ha hm0
  have hl1 := (div_lt_one hm0).mpr hm
  refine ⟨hl, ?_⟩
  by_cases h : m-1 ≤ a
  · rw [if_pos h]
    refine ⟨hl1, le_rfl, fun p => ⟨fun hp => ⟨(div_le_iff₀ hm0).mpr (by linarith [hp.2.2]), hp.1.2⟩, ?_⟩⟩
    rintro ⟨hpl,hpu⟩
    have hp0 := hl.trans_le hpl
    refine ⟨⟨hp0,hpu⟩,?_,by linarith [(div_le_iff₀ hm0).mp hpl]⟩
    by_cases h' : 0 < m-1
    · exact (mul_lt_mul_of_pos_left hpu h').trans_le (by simpa using h)
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h') hp0.le).trans_lt ha
  · rw [if_neg h]
    have hh := lt_of_not_ge h
    have h0 := ha.trans hh
    have hu1 := (div_lt_one h0).mpr hh
    refine ⟨div_lt_div_of_pos_left ha h0 (by linarith), hu1.le, fun p => ?_⟩
    constructor
    · intro hp
      exact ⟨(div_le_iff₀ hm0).mpr (by linarith [hp.2.2]),(lt_div_iff₀ h0).mpr (by linarith [hp.2.1])⟩
    · rintro ⟨hpl,hpu⟩
      exact ⟨⟨hl.trans_le hpl,hpu.trans hu1⟩,by linarith [(lt_div_iff₀ h0).mp hpu],by linarith [(div_le_iff₀ hm0).mp hpl]⟩

lemma roundedMain (r : ℕ) (a d : ℝ) (ha : 0 < a) :
      let B := fun n p => binomialCDF n r p
      let F := poissonCDF a r
      let left := fun n : ℕ => a / ((n : ℝ) + d)
      let right := fun n : ℕ => if (n : ℝ) + d - 1 ≤ a then 1 else a / ((n : ℝ) + d - 1)
      ((∀ n ≥ r, ∀ p ∈ Ioo (0 : ℝ) 1, ⌈a / p - d⌉ = (n : ℤ) → B n p < F) ↔
        ∀ n ≥ r, a < (n : ℝ) + d → B n (left n) < F) ∧
      ((∀ n ≥ r, ∀ p ∈ Ioo (0 : ℝ) 1, ⌈a / p - d⌉ = (n : ℤ) → F < B n p) ↔
        ∀ n ≥ r, a < (n : ℝ) + d → F ≤ B n (right n)) := by
  dsimp only
  let l := fun n : ℕ => a / ((n : ℝ) + d)
  let u := fun n : ℕ => if (n : ℝ) + d - 1 ≤ a then 1 else a / ((n : ℝ) + d - 1)
  have hc (n : ℕ) (hm : a < (n : ℝ)+d) : 0 < l n ∧ l n < u n ∧ u n ≤ 1 ∧
      ∀ p : ℝ, (p ∈ Ioo 0 1 ∧ ⌈a/p-d⌉ = (n : ℤ)) ↔ l n ≤ p ∧ p < u n := by
    obtain ⟨hl,hlu,hu,h⟩ := cell_eq ha hm
    refine ⟨hl,hlu,hu,fun p => ⟨fun hp => (h p).mp ⟨hp.1,(ceil_cell hp.1.1 n).mp hp.2⟩,?_⟩⟩
    intro hp
    obtain ⟨hp',hp''⟩ := (h p).mpr hp
    exact ⟨hp',(ceil_cell hp'.1 n).mpr hp''⟩
  have hm (n : ℕ) (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (he : ⌈a/p-d⌉ = (n : ℤ)) : a < (n : ℝ)+d := by
    have hh := ((ceil_cell hp.1 n).mp he).2
    have hn : 0 < (n : ℝ)+d := by
      by_contra! h
      exact ha.not_ge (hh.trans (mul_nonpos_of_nonpos_of_nonneg h hp.1.le))
    exact hh.trans_lt (by simpa using mul_lt_mul_of_pos_left hp.2 hn)
  constructor
  · constructor
    · intro h n hn hmn
      obtain ⟨hl,hlu,hu,hce⟩ := hc n hmn
      obtain ⟨hp,he⟩ := (hce (l n)).mpr ⟨le_rfl,hlu⟩
      exact h n hn _ hp he
    · intro h n hn p hp he
      have hmn := hm n p hp he
      obtain ⟨hl,hlu,hu,hce⟩ := hc n hmn
      have hpl := ((hce p).mp ⟨hp,he⟩).1
      rcases hn.eq_or_lt with hnr | hn
      · subst n
        simpa [bin_diag] using h r le_rfl hmn
      · exact ((bin_anti hn).antitoneOn ⟨hl.le,hlu.le.trans hu⟩ ⟨hp.1.le,hp.2.le⟩ hpl).trans_lt (h n hn.le hmn)
  · constructor
    · intro h n hn hmn
      obtain ⟨hl,hlu,hu,hce⟩ := hc n hmn
      have hcont : Continuous (binomialCDF n r) := by unfold binomialCDF; fun_prop
      apply bound_at hlu hcont.continuousAt
      intro p hp
      obtain ⟨hp',he⟩ := (hce p).mpr ⟨hp.1.le,hp.2⟩
      exact h n hn _ hp' he
    · intro h n hn p hp he
      have hmn := hm n p hp he
      obtain ⟨hl,hlu,hu,hce⟩ := hc n hmn
      have hpu := ((hce p).mp ⟨hp,he⟩).2
      rcases hn.eq_or_lt with hnr | hn
      · subst n
        rw [bin_diag]
        exact pt_lt_one r ha
      · exact (h n hn.le hmn).trans_lt (bin_anti hn ⟨hp.1.le,hp.2.le⟩ ⟨hl.le.trans hlu.le,hu⟩ hpu)

lemma eval_tail (r : ℕ) (a b p : ℝ) :
    (tailPoly r a b).eval p = ∑ j ∈ range r, (1 / (j.factorial : ℝ)) *
      ∏ i ∈ range j, (a + ((i : ℝ) - b) * p) := by
  simp only [tailPoly, eval_finsetSum, eval_mul, eval_prod, eval_add, eval_C, eval_X]

lemma eval_zero (r : ℕ) (a b : ℝ) :
    (tailPoly r a b).eval 0 = ∑ j ∈ range r, a^j / (j.factorial : ℝ) := by
  rw [eval_tail]
  simp [Finset.prod_const, div_eq_mul_inv, mul_comm]

lemma eval_scale (r : ℕ) (a b p : ℝ) (hp : p ≠ 0) :
    (tailPoly r a b).eval p = ∑ j ∈ range r, cf (a/p-b) j * p^j := by
  rw [eval_tail]
  apply Finset.sum_congr rfl
  intro j hj
  have hprod : (∏ _i ∈ range j, p) = p^j := by simp
  have he : (∏ i ∈ range j, (a/p-b+(i:ℝ))) * p^j = ∏ i ∈ range j, (a + ((i : ℝ)-b)*p) := by
    rw [← hprod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    field_simp
    ring
  rw [cf, one_div, div_eq_mul_inv, mul_right_comm, he, mul_comm]

lemma tail_pos (r : ℕ) (a b p : ℝ) (hr : 0 < r) (hp : 0 ≤ p) (ha : b*p ≤ a) :
    0 < (tailPoly r a b).eval p := by
  rw [eval_tail]
  apply Finset.sum_pos'
  · intro j hj
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i hi => ?_)
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hp]
  · exact ⟨0, Finset.mem_range.mpr hr, by simp⟩

lemma eval_boundary (r : ℕ) (a b p : ℝ) (hr : 0 < r) (h : a = b*p) :
    (tailPoly r a b).eval p = 1 := by
  rw [eval_tail, Finset.sum_eq_single 0]
  · simp
  · intro j hj hne
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hne))]
    · simp
    · simp [h]
  · simp [hr]

lemma limit_left (Q : ℝ[X]) (a b : ℝ) :
    Tendsto (fun p : ℝ => (1-p)^(a/p-b) * Q.eval p) (𝓝[>] 0) (𝓝 (Real.exp (-a) * Q.eval 0)) := by
  have hlog : HasDerivAt (fun p : ℝ => Real.log (1-p)) (-1) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_sub 1).log (by norm_num : (1:ℝ)-id 0 ≠ 0))
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hlog).2
  have hq : Tendsto (fun p : ℝ => Real.log (1-p) / p) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa [slope_fun_def_field] using hs
  have hl : Tendsto (fun p : ℝ => Real.log (1-p)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hlog.continuousAt.continuousWithinAt (s := Ioi 0)).tendsto
  have he : Tendsto (fun p : ℝ => Real.exp (a*(Real.log (1-p)/p)-b*Real.log (1-p)))
      (𝓝[>] 0) (𝓝 (Real.exp (-a))) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp ((hq.const_mul a).sub (hl.const_mul b))
  apply (he.mul (Q.continuous.continuousAt (x := 0)).continuousWithinAt).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with p hp
  rw [Real.rpow_def_of_pos (sub_pos.mpr hp)]
  congr 2
  ring

lemma limit_right (r : ℕ) (a b : ℝ) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun p : ℝ => (1-p)^(a/p-b) * (tailPoly r a b).eval p)
      (𝓝[<] (min 1 (a/b))) (𝓝 (if b < a then 0 else 1)) := by
  let Q := tailPoly r a b
  let E := fun p : ℝ => (1-p)^(a/p-b) * Q.eval p
  change Tendsto E _ _
  rcases lt_trichotomy a b with hab | rfl | hba
  · have h0 := div_pos ha hb
    have h1 := (div_lt_one hb).mpr hab
    rw [min_eq_right h1.le, if_neg hab.not_gt]
    have he : a / (a/b) = b := by field_simp
    have hq : Q.eval (a/b) = 1 := eval_boundary r a b _ hr (by field_simp)
    have hc : ContinuousAt E (a/b) := by
      apply ContinuousAt.mul
      · apply (continuousAt_const.sub continuousAt_id).rpow
        · fun_prop (disch := positivity)
        · exact Or.inl (sub_pos.mpr h1).ne'
      · exact Q.continuous.continuousAt
    have hv : E (a/b) = 1 := by simp [E,he,hq]
    exact hv ▸ hc.continuousWithinAt
  · rw [div_self ha.ne', min_self, if_neg (lt_irrefl a)]
    let G := fun p : ℝ => Real.exp ((a/p)*((1-p)*Real.log (1-p))) * Q.eval p
    have hc : ContinuousAt G 1 := by
      have hlog : Continuous (fun p : ℝ => (1-p)*Real.log (1-p)) :=
        Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
      have hdiv : ContinuousAt (fun p : ℝ => a/p) 1 := continuousAt_const.div continuousAt_id one_ne_zero
      exact (Real.continuous_exp.continuousAt.comp (hdiv.mul hlog.continuousAt)).mul Q.continuous.continuousAt
    have hq : Q.eval 1 = 1 := eval_boundary r a a _ hr (by ring)
    have hG : G 1 = 1 := by simp [G,hq]
    have ht : Tendsto G (𝓝[<] (1:ℝ)) (𝓝 1) := by simpa only [hG] using (hc.continuousWithinAt (s := Iio 1)).tendsto
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))] with p hp hp0
    change p < 1 at hp
    change 0 < p at hp0
    dsimp [E,G]
    rw [Real.rpow_def_of_pos (sub_pos.mpr hp)]
    congr 2
    field_simp
  · rw [min_eq_left ((le_div_iff₀ hb).mpr (by simpa using hba.le)), if_pos hba]
    have hc : ContinuousAt E 1 := by
      apply ContinuousAt.mul
      · exact (continuousAt_const.sub continuousAt_id).rpow (continuousAt_const.div continuousAt_id one_ne_zero |>.sub continuousAt_const) (Or.inr (by simpa using sub_pos.mpr hba))
      · exact Q.continuous.continuousAt
    have he : E 1 = 0 := by simp [E, Real.zero_rpow (sub_pos.mpr hba).ne']
    exact he ▸ hc.continuousWithinAt

noncomputable def stat (Q : ℝ[X]) (a b p : ℝ) : ℝ :=
  p^2 * Q.derivative.eval p / Q.eval p - a*Real.log (1-p) + (b*p^2-a*p)/(1-p)

noncomputable def statPoly (Q : ℝ[X]) (a b : ℝ) : ℝ[X] :=
  (1-X)^2 * (C 2 * Q.derivative * Q + X * (Q.derivative.derivative * Q - Q.derivative^2)) +
    (C (2*b-a) - C b * X) * Q^2

lemma stat_der (Q : ℝ[X]) (a b p : ℝ) (h1 : p < 1) (hq : Q.eval p ≠ 0) :
    HasDerivAt (stat Q a b) (p * (statPoly Q a b).eval p / ((1-p)^2 * Q.eval p ^ 2)) p := by
  have h := hasDerivAt_id p
  have hs := h.const_sub (1:ℝ)
  have hn : 1-p ≠ 0 := (sub_pos.mpr h1).ne'
  have h₁ := ((h.pow 2).mul (Q.derivative.hasDerivAt p)).div (Q.hasDerivAt p) hq
  have h₂ := ((hs.log hn).const_mul a)
  have h₃ := (((h.pow 2).const_mul b).sub (h.const_mul a)).div hs hn
  refine HasDerivAt.congr_deriv ((h₁.sub h₂).add h₃) ?_
  simp only [statPoly, eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
  field_simp
  ring

lemma expo_der (Q : ℝ[X]) (a b p : ℝ) (h0 : 0 < p) (h1 : p < 1) (hq : 0 < Q.eval p) :
    HasDerivAt (fun y : ℝ => (1-y)^(a/y-b) * Q.eval y)
      (((1-p)^(a/p-b) * Q.eval p) * (stat Q a b p / p^2)) p := by
  have h := hasDerivAt_id p
  have hb := sub_pos.mpr h1
  have hs := (h.const_sub (1:ℝ)).rpow (((hasDerivAt_const p a).div h h0.ne').sub_const b) hb
  refine HasDerivAt.congr_deriv (hs.mul (Q.hasDerivAt p)) ?_
  simp only [stat, Pi.div_apply, id_eq]
  have he : (1-p)^(a/p-b) = (1-p)^(a/p-b-1) * (1-p) := by
    conv_lhs => rw [show a/p-b = (a/p-b-1)+1 by ring, Real.rpow_add hb, Real.rpow_one]
  rw [he]
  generalize (1-p)^(a/p-b-1) = t
  field_simp [h0.ne', hb.ne', hq.ne']
  ring

lemma finite_separated {S T : Set ℝ} (hT : T.Finite)
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → ∃ z ∈ T, z ∈ Ioo x y) : S.Finite := by
  classical
  let f (x : ℝ) := hT.toFinset.filter (fun z => z < x)
  let g (x : S) : Fin (hT.toFinset.card + 1) := ⟨(f x).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
  have hh (x y : S) (hxy : x.val < y.val) : (g x).val < (g y).val := by
    obtain ⟨z,hz,hzy⟩ := h x x.2 y y.2 hxy
    have hsub : f x ⊆ f y := by
      intro w hw
      simp only [f, Finset.mem_filter] at hw ⊢
      exact ⟨hw.1,hw.2.trans hxy⟩
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub, fun he => ?_⟩
    have hy : z ∈ f y := by simp [f,hz,hzy.2]
    have hx : z ∉ f x := by simp [f,hz,hzy.1.not_gt]
    exact hx (he ▸ hy)
  apply Finite.of_injective g
  intro x y he
  apply Subtype.ext
  rcases lt_trichotomy x.val y.val with hxy | hxy | hxy
  · exact ((hh x y hxy).ne (congrArg Fin.val he)).elim
  · exact hxy
  · exact ((hh y x hxy).ne (congrArg Fin.val he.symm)).elim

lemma closed_extension {f : ℝ → ℝ} {u L R : ℝ} (hu : 0 < u)
    (hc : ∀ p ∈ Ioo 0 u, ContinuousAt f p)
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 L)) (h1 : Tendsto f (𝓝[<] u) (𝓝 R)) :
    ∃ g : ℝ → ℝ, g 0 = L ∧ g u = R ∧ EqOn g f (Ioo 0 u) ∧ ContinuousOn g (Icc 0 u) := by
  classical
  let g := Function.update (Function.update f u R) 0 L
  have hg : EqOn g f (Ioo 0 u) := fun x hx => by simp [g,hx.1.ne',hx.2.ne]
  refine ⟨g, by simp [g], by simp [g,hu.ne'],hg,?_⟩
  have hcomm : g = Function.update (Function.update f 0 L) u R := by
    funext x
    by_cases hx : x = 0
    · subst x; simp [g,hu.ne]
    · by_cases hx' : x = u
      · subst x; simp [g,hu.ne']
      · simp [g,hx,hx']
  intro x hx
  rcases hx.1.eq_or_lt with he | he
  · subst x
    change ContinuousWithinAt (Function.update (Function.update f u R) 0 L) (Icc 0 u) 0
    rw [continuousWithinAt_update_same]
    have hs : Icc 0 u \ ({0} : Set ℝ) ⊆ Ioi 0 := fun x hx => lt_of_le_of_ne hx.1.1 (by simpa using Ne.symm hx.2)
    refine (h0.mono_left (nhdsWithin_mono _ hs)).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)] with x hx
    exact (Function.update_of_ne (show x ≠ u from (show x < u from hx).ne) _ _).symm
  · rcases hx.2.eq_or_lt with he' | he'
    · subst x
      rw [hcomm, continuousWithinAt_update_same]
      have hs : Icc 0 u \ ({u} : Set ℝ) ⊆ Iio u := fun x hx => lt_of_le_of_ne hx.1.2 (by simpa using hx.2)
      refine (h1.mono_left (nhdsWithin_mono _ hs)).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu)] with x hx
      exact (Function.update_of_ne (show x ≠ 0 from (show 0 < x from hx).ne') _ _).symm
    · have hmem : Ioo 0 u ∈ 𝓝 x := Ioo_mem_nhds he he'
      exact ((hc x ⟨he,he'⟩).congr (mem_of_superset hmem (fun y hy => (hg hy).symm))).continuousWithinAt

lemma crit_max {f d : ℝ → ℝ} {u : ℝ}
    (hc : ContinuousOn f (Icc 0 u)) (hd : ∀ p ∈ Ioo 0 u, HasDerivAt f (d p) p)
    (hu0 : f u < f 0) (hcrit : ∀ p ∈ Ioo 0 u, d p = 0 → f p < f 0) :
    ∀ p ∈ Ioo 0 u, f p < f 0 := by
  intro p hp
  by_contra! hbad
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨p,hp.1.le,hp.2.le⟩ hc
  have hpm : f p ≤ f x := hm ⟨hp.1.le,hp.2.le⟩
  have hxu : x < u := lt_of_le_of_ne hx.2 (fun h => hu0.not_ge (h ▸ hbad.trans hpm))
  have hlocal (z : ℝ) (hz : z ∈ Ioo 0 u) (hm' : IsMaxOn f (Icc 0 u) z) : d z = 0 := by
    exact (hm'.isLocalMax (Icc_mem_nhds hz.1 hz.2)).hasDerivAt_eq_zero (hd z hz)
  rcases hx.1.eq_or_lt with h | h
  · have hmp : IsMaxOn f (Icc 0 u) p := fun y hy => (hm hy).trans (h ▸ hbad)
    exact hbad.not_gt (hcrit p hp (hlocal p hp hmp))
  · exact (hbad.trans hpm).not_gt (hcrit x ⟨h,hxu⟩ (hlocal x ⟨h,hxu⟩ hm))

lemma right_le {f : ℝ → ℝ} {u L : ℝ} (hu : 0 < u)
    (hc : ContinuousOn f (Icc 0 u)) (h : ∀ p ∈ Ioo 0 u, f p < L) : f u ≤ L := by
  have hcl : u ∈ closure (Ioo 0 u) := by rw [closure_Ioo hu.ne]; exact ⟨hu.le,le_rfl⟩
  have hh : Tendsto f (𝓝[Ioo 0 u] u) (𝓝 (f u)) := (hc u ⟨hu.le,le_rfl⟩).mono Ioo_subset_Icc_self
  have : (𝓝[Ioo 0 u] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact le_of_tendsto hh (eventually_of_mem self_mem_nhdsWithin fun p hp => (h p hp).le)

lemma continuousMain (k : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      let Q := tailPoly (k+1) a b
      let C := criticalPoints Q a b
      let D := Ioo 0 (min 1 (a / b))
      let E := fun p : ℝ => (1 - p) ^ (a / p - b) * Q.eval p
      let L := Real.exp (-a) * Q.eval 0
      C.Finite ∧
        ((∀ p ∈ D, 0 < integralDifference (k+1) a b p) ↔ b < a ∧ ∀ p ∈ C, E p < L) ∧
        ((∀ p ∈ D, integralDifference (k+1) a b p < 0) ↔ a ≤ b ∧ ∀ p ∈ C, L < E p) := by
  dsimp only
  let Q := tailPoly (k+1) a b
  let u := min 1 (a/b)
  let E := fun p : ℝ => (1-p)^(a/p-b) * Q.eval p
  let L := Real.exp (-a) * Q.eval 0
  let R : ℝ := if b < a then 0 else 1
  let P := statPoly Q a b
  let K := criticalPoints Q a b
  let d := fun p : ℝ => E p * (stat Q a b p / p^2)
  let v := fun p : ℝ => p * P.eval p / ((1-p)^2 * Q.eval p ^ 2)
  have hr : 0 < k+1 := by omega
  have hu : 0 < u := lt_min (by norm_num) (div_pos ha hb)
  have h1 {p : ℝ} (hp : p < u) : p < 1 := hp.trans_le (min_le_left _ _)
  have hm {p : ℝ} (hp : p < u) : b*p < a := by
    simpa only [mul_comm] using (lt_div_iff₀ hb).mp (hp.trans_le (min_le_right _ _))
  have hQ {p : ℝ} (hp : 0 ≤ p) (hpu : p < u) : 0 < Q.eval p := tail_pos _ _ _ _ hr hp (hm hpu).le
  have hv (p : ℝ) (hp : 0 ≤ p) (hpu : p < u) : HasDerivAt (stat Q a b) (v p) p :=
    stat_der Q a b p (h1 hpu) (hQ hp hpu).ne'
  have hd (p : ℝ) (hp : p ∈ Ioo 0 u) : HasDerivAt E (d p) p := expo_der Q a b p hp.1 (h1 hp.2) (hQ hp.1.le hp.2)
  have hd0 (p : ℝ) (hp : p ∈ Ioo 0 u) : d p = 0 ↔ stat Q a b p = 0 := by
    have he : 0 < E p := mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr (h1 hp.2)) _) (hQ hp.1.le hp.2)
    simp [d, mul_eq_zero, div_eq_zero_iff, he.ne', hp.1.ne']
  have hL : L = pt (k+1) a := by simp only [L, Q, eval_zero, pt]
  have hL0 : 0 < L := hL ▸ pt_pos k ha.le
  have hL1 : L < 1 := hL ▸ pt_lt_one k ha
  have hRL : R ≠ L := by
    by_cases h : b < a
    · simpa [R,h] using hL0.ne
    · simpa [R,h] using hL1.ne'
  obtain ⟨G,hG0,hGu,hGE,hGc⟩ := closed_extension hu (fun p hp => (hd p hp).continuousAt)
    (limit_left Q a b) (limit_right (k+1) a b hr ha hb)
  change G 0 = L at hG0
  change G u = R at hGu
  have hGd (p : ℝ) (hp : p ∈ Ioo 0 u) : HasDerivAt G (d p) p :=
    (hd p hp).congr_of_eventuallyEq (mem_of_superset (Ioo_mem_nhds hp.1 hp.2) fun y hy => hGE hy)
  have hM (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y < u) :
      ∃ t ∈ Ioo x y, v t = (stat Q a b y - stat Q a b x)/(y-x) := by
    apply exists_hasDerivAt_eq_slope _ v hxy
    · intro p hp
      exact (hv p (hx.trans hp.1) (hp.2.trans_lt hy)).continuousAt.continuousWithinAt
    · intro p hp
      exact hv p (hx.trans hp.1.le) (hp.2.trans hy)
  have hP : P ≠ 0 := by
    intro hp
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope G d hu hGc hGd
    obtain ⟨t,ht,ht'⟩ := hM 0 c le_rfl hc.1 hc.2
    have hs0 : stat Q a b 0 = 0 := by simp [stat]
    have hvt : v t = 0 := by simp [v,hp]
    rw [hvt, hs0, sub_zero, sub_zero] at ht'
    have hsc := (div_eq_zero_iff.mp ht'.symm).resolve_right hc.1.ne'
    rw [(hd0 c hc).mpr hsc,hG0,hGu,sub_zero] at he
    exact hRL (sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right hu.ne'))
  have hK : K.Finite := by
    apply finite_separated (Polynomial.finite_setOfPred_isRoot hP)
    intro x hx y hy hxy
    change x ∈ Ioo 0 u ∧ stat Q a b x = 0 at hx
    change y ∈ Ioo 0 u ∧ stat Q a b y = 0 at hy
    obtain ⟨t,ht,he⟩ := hM x y hx.1.1.le hxy hy.1.2
    rw [hx.2,hy.2,sub_self,zero_div] at he
    have ht0 := hx.1.1.trans ht.1
    have ht1 := ht.2.trans hy.1.2
    have hden : (1-t)^2 * Q.eval t ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ (sub_pos.mpr (h1 ht1)).ne') (pow_ne_zero _ (hQ ht0.le ht1).ne')
    refine ⟨t,?_,ht⟩
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right hden)).resolve_left ht0.ne'
  have hV (p : ℝ) (hp : p ∈ Ioo 0 u) : integralDifference (k+1) a b p = L - G p := by
    have hw : 0 < a/p - b := sub_pos.mpr ((lt_div_iff₀ hp.1).mpr (hm hp.2))
    unfold integralDifference
    rw [beta_tail k hw hp.1.le (h1 hp.2), gamma_tail k ha.le, hL, hGE hp]
    have he : E p = bt (k+1) (a/p-b) p := by
      change (1-p)^(a/p-b) * (tailPoly (k+1) a b).eval p = _
      rw [eval_scale _ _ _ _ hp.1.ne', bt]
    rw [he]
    ring
  change K.Finite ∧ ((∀ p ∈ Ioo 0 u, 0 < integralDifference (k+1) a b p) ↔ b < a ∧ ∀ p ∈ K, E p < L) ∧
    ((∀ p ∈ Ioo 0 u, integralDifference (k+1) a b p < 0) ↔ a ≤ b ∧ ∀ p ∈ K, L < E p)
  refine ⟨hK, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · intro H
    have h (p : ℝ) (hp : p ∈ Ioo 0 u) : G p < L := by simpa [hV p hp] using H p hp
    have hR := right_le hu hGc h
    rw [hGu] at hR
    refine ⟨?_, fun p hp => (hGE hp.1) ▸ h p hp.1⟩
    by_contra! hn
    rw [show R = 1 by simp [R,hn.not_gt]] at hR
    exact hL1.not_ge hR
  · rintro ⟨hba,H⟩
    have he : G u < G 0 := by simpa [hGu,hG0,R,hba] using hL0
    have h (p : ℝ) (hp : p ∈ Ioo 0 u) (hdz : d p = 0) : G p < G 0 := by
      rw [hGE hp,hG0]
      exact H p ⟨hp,(hd0 p hp).mp hdz⟩
    intro p hp
    rw [hV p hp,sub_pos,← hG0]
    exact crit_max hGc hGd he h p hp
  · intro H
    have h (p : ℝ) (hp : p ∈ Ioo 0 u) : L < G p := by simpa [hV p hp] using H p hp
    have hR := right_le hu hGc.neg (fun p hp => neg_lt_neg (h p hp))
    change -G u ≤ -L at hR
    rw [hGu] at hR
    refine ⟨?_, fun p hp => (hGE hp.1) ▸ h p hp.1⟩
    by_contra! hn
    rw [show R = 0 by simp [R,hn]] at hR
    linarith
  · rintro ⟨hab,H⟩
    have he : -G u < -G 0 := by simpa [hGu,hG0,R,hab.not_gt] using neg_lt_neg hL1
    have h (p : ℝ) (hp : p ∈ Ioo 0 u) (hdz : -d p = 0) : -G p < -G 0 := by
      rw [hGE hp,hG0]
      exact neg_lt_neg (H p ⟨hp,(hd0 p hp).mp (neg_eq_zero.mp hdz)⟩)
    intro p hp
    rw [hV p hp,sub_neg,← hG0, ← neg_lt_neg_iff]
    exact crit_max hGc.neg (fun p hp => (hGd p hp).neg) he h p hp
end OMA.S_mo_143589

open OMA.S_mo_143589 in
theorem OMA.solution : type_of% @OMA.S_mo_143589.main := by
  constructor
  · intro r a b hr ha hb
    cases r with
    | zero => omega
    | succ k => exact continuousMain k a b ha hb
  · exact roundedMain