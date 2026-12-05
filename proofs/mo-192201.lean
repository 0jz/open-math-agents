import OMAStatements.S_mo_192201

open OMA.S_mo_192201 Filter
open scoped BigOperators Topology

namespace NewtonProof

lemma basis_shift (x : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * Ring.choose (x + 1) (n + 1) = (x + 1) * Ring.choose x n := by
  simpa [Nat.choose_one_right, nsmul_eq_mul] using Ring.choose_add_smul_choose x n 1

lemma basis_rec (x : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * Ring.choose x (n + 1) = (x - n) * Ring.choose x n := by
  have h := basis_shift x n
  rw [Ring.choose_succ_succ] at h
  linear_combination h

lemma basis_neg (n : ℕ) : Ring.choose (-1 : ℂ) n = (-1 : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    apply mul_left_cancel₀ hn
    rw [basis_rec, ih, pow_succ]
    ring

lemma coeff_alt (f : ℂ → ℂ) (n : ℕ) :
    Ring.choose (-1 : ℂ) n * dividedCoeffs (newtonCoeff f) n = alternatingTerm f n := by
  rw [basis_neg, dividedCoeffs, newtonCoeff, fwdDiff_iter_eq_sum_shift]
  unfold alternatingTerm
  simp only [zero_add, nsmul_one, div_eq_inv_mul, mul_one]
  rw [mul_left_comm ((-1 : ℂ)^n)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa using Finset.mem_range.mp hk
  rw [zsmul_eq_mul]
  push_cast
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ k := by
    calc
      _ = ((-1 : ℂ) ^ (n - k) * (-1 : ℂ) ^ (n - k)) * (-1 : ℂ) ^ k := by
        conv_lhs => lhs; rw [← Nat.sub_add_cancel hkn, pow_add]
        ring
      _ = _ := by rw [← mul_pow]; simp
  linear_combination ((n.choose k : ℂ) * f (k : ℂ)) * hsign

lemma coeff_add (f g : ℂ → ℂ) (n : ℕ) :
    newtonCoeff (fun x => f x + g x) n = newtonCoeff f n + newtonCoeff g n := by
  simp only [newtonCoeff, fwdDiff_iter_eq_sum_shift, zsmul_add, Finset.sum_add_distrib]

lemma coeff_diff (f : ℂ → ℂ) (n : ℕ) :
    newtonCoeff (fwdDiff (1 : ℂ) f) n = newtonCoeff f (n + 1) := by
  simp only [newtonCoeff, Function.iterate_succ_apply]

lemma iter_mul (f : ℂ → ℂ) (n : ℕ) (x : ℂ) :
    (fwdDiff (1 : ℂ))^[n+1] (fun y => y * f y) x =
      (x + (n : ℂ) + 1) * (fwdDiff (1 : ℂ))^[n+1] f x +
        ((n : ℂ) + 1) * (fwdDiff (1 : ℂ))^[n] f x := by
  induction n generalizing x with
  | zero => simp [fwdDiff]; ring
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ (n+1), fwdDiff, ih, ih]
    rw [Function.iterate_succ_apply' _ (n+1), fwdDiff]
    have he : (fwdDiff (1 : ℂ))^[n+1] f x =
        (fwdDiff (1 : ℂ))^[n] f (x + 1) - (fwdDiff (1 : ℂ))^[n] f x := by
      rw [Function.iterate_succ_apply', fwdDiff]
    simp only [Nat.cast_succ]
    linear_combination -((n : ℂ) + 1) * he

lemma coeff_mul (f : ℂ → ℂ) (n : ℕ) : newtonCoeff (fun x => x * f x) n =
    (n : ℂ) * (newtonCoeff f n + newtonCoeff f (n - 1)) := by
  cases n with
  | zero => simp [newtonCoeff]
  | succ n => simpa [newtonCoeff, Nat.cast_succ, mul_add] using iter_mul f n 0

noncomputable def ps (a : ℕ → ℂ) (N : ℕ) : ℂ := ∑ n ∈ Finset.range N, a n

noncomputable def ns (a : ℕ → ℂ) (x : ℂ) (N : ℕ) : ℂ :=
  ps (fun n => Ring.choose x n * a n) N

lemma shift_limit {p : ℕ → ℂ} {v : ℂ} :
    Tendsto (fun N => p (N + 1)) atTop (𝓝 v) ↔ Tendsto p atTop (𝓝 v) := by
  exact tendsto_add_atTop_iff_nat 1

lemma inverse_eq {a : ℕ → ℂ} {x v : ℂ} (h : HasNewtonSum a x v) :
    newtonInverse a x = v := by
  classical
  have he : ∃ z, HasNewtonSum a x z := ⟨v, h⟩
  rw [newtonInverse, dif_pos he]
  exact tendsto_nhds_unique (Classical.choose_spec he) h

lemma at_nat (a : ℕ → ℂ) (m : ℕ) : HasNewtonSum a (m : ℂ) (ns a m (m + 1)) := by
  apply tendsto_atTop_of_eventually_const (i₀ := m + 1)
  intro N hN
  unfold ns ps
  have he := Finset.sum_range_add_sum_Ico (fun n => Ring.choose (m : ℂ) n * a n) hN
  have hz : ∑ n ∈ Finset.Ico (m + 1) N, Ring.choose (m : ℂ) n * a n = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by have := (Finset.mem_Ico.mp hi).1; omega)]
    simp
  simpa only [hz, add_zero] using he.symm

lemma at_nat_coeff (f : ℂ → ℂ) (m : ℕ) : HasNewtonSum (newtonCoeff f) (m : ℂ) (f (m : ℂ)) := by
  convert at_nat (newtonCoeff f) m using 1
  simpa [ns, ps, Ring.choose_natCast, newtonCoeff, nsmul_eq_mul] using
    shift_eq_sum_fwdDiff_iter (1 : ℂ) f m 0

lemma at_zero (a : ℕ → ℂ) : HasNewtonSum (antidifferenceCoeffs a) 0 0 := by
  simpa [ns, ps, antidifferenceCoeffs] using at_nat (antidifferenceCoeffs a) 0

lemma ns_shift (a : ℕ → ℂ) (x : ℂ) (N : ℕ) :
    ns (antidifferenceCoeffs a) x (N + 1) =
      ps (fun n => Ring.choose x (n + 1) * a n) N := by
  unfold ns ps
  rw [Finset.sum_range_succ']
  simp [antidifferenceCoeffs]

lemma diff_sum {a : ℕ → ℂ} {x u w : ℂ} (hu : HasNewtonSum (antidifferenceCoeffs a) x u)
    (hw : HasNewtonSum (antidifferenceCoeffs a) (x + 1) w) : HasNewtonSum a x (w - u) := by
  have h : Tendsto (fun N => ns (antidifferenceCoeffs a) (x + 1) (N + 1) -
    ns (antidifferenceCoeffs a) x (N + 1)) atTop (𝓝 (w - u)) :=
    (shift_limit.mpr hw).sub (shift_limit.mpr hu)
  change Tendsto (ns a x) atTop (𝓝 (w - u))
  apply h.congr
  intro N
  rw [ns_shift, ns_shift, ns, ps, ps, ps, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [Ring.choose_succ_succ]
  ring

lemma mul_sum_shift (a : ℕ → ℂ) (x : ℂ) (N : ℕ) :
    ns (antidifferenceCoeffs a) (x + 1) (N + 1) = (x + 1) * ns (dividedCoeffs a) x N := by
  rw [ns_shift, ns, ps, ps, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  unfold dividedCoeffs
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  field_simp
  linear_combination a n * basis_shift x n

lemma divide_forward {a : ℕ → ℂ} {x v : ℂ} (h : HasNewtonSum (dividedCoeffs a) x v) :
    HasNewtonSum (antidifferenceCoeffs a) (x + 1) ((x + 1) * v) := by
  have ht : Tendsto (ns (dividedCoeffs a) x) atTop (𝓝 v) := h
  apply shift_limit.mp
  exact (tendsto_const_nhds.mul ht).congr (fun n => (mul_sum_shift a x n).symm)

lemma divide_sum (a : ℕ → ℂ) (x v : ℂ) (hx : x ≠ -1) :
    HasNewtonSum (dividedCoeffs a) x v ↔ HasNewtonSum (antidifferenceCoeffs a) (x + 1) ((x + 1) * v) := by
  refine ⟨divide_forward, fun h => ?_⟩
  have ht := shift_limit.mpr (show Tendsto (ns (antidifferenceCoeffs a) (x + 1)) atTop (𝓝 ((x + 1) * v)) from h)
  have hw := ht.congr (mul_sum_shift a x)
  have hne : x + 1 ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using hx
  have he (z : ℂ) : (x + 1)⁻¹ * ((x + 1) * z) = z := by simp [hne]
  change Tendsto (ns (dividedCoeffs a) x) atTop (𝓝 v)
  simpa only [he] using (tendsto_const_nhds (x := (x + 1)⁻¹)).mul hw

lemma at_nat_diff (f : ℂ → ℂ) (m : ℕ) :
    fwdDiff (1 : ℂ) (newtonInverse (antidifferenceCoeffs (newtonCoeff f))) (m : ℂ) = f (m : ℂ) := by
  let b := antidifferenceCoeffs (newtonCoeff f)
  obtain ⟨u, hu⟩ : ∃ u, HasNewtonSum b (m : ℂ) u := ⟨_, at_nat b m⟩
  obtain ⟨w, hw⟩ : ∃ w, HasNewtonSum b ((m : ℂ) + 1) w := by
    exact ⟨_, by simpa only [Nat.cast_succ] using at_nat b (m + 1)⟩
  rw [fwdDiff, inverse_eq hu, inverse_eq hw]
  exact tendsto_nhds_unique (diff_sum hu hw) (at_nat_coeff f m)

lemma ps_succ (a : ℕ → ℂ) (n : ℕ) : ps a (n + 1) = ps a n + a n :=
  Finset.sum_range_succ _ _

noncomputable def wt (y : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => wt y n * (1 - y / ((n : ℝ) + 1))

lemma wt_basis (y : ℝ) (n : ℕ) :
    Ring.choose ((y : ℂ) - 1) n = (wt y n : ℂ) * (-1 : ℂ) ^ n := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    apply mul_left_cancel₀ hn
    rw [basis_rec, ih, wt, pow_succ]
    push_cast
    field_simp
    ring

lemma wt_zero (n : ℕ) : wt 0 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wt, ih]

lemma wt_cont (n : ℕ) : Continuous (fun y => wt y n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => simp only [wt]; fun_prop

lemma wt_bounds {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    (∀ n, 0 ≤ wt y n) ∧ Antitone (wt y) ∧ (∀ n, wt y n ≤ 1) := by
  have hf (n : ℕ) : 0 ≤ y / ((n : ℝ) + 1) ∧ y / ((n : ℝ) + 1) ≤ 1 := by
    refine ⟨div_nonneg hy.1 (by positivity), (div_le_iff₀ (by positivity)).2 ?_⟩
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hy' := hy.2
    linarith
  have hp (n : ℕ) : 0 ≤ wt y n := by
    induction n with
    | zero => exact zero_le_one
    | succ n ih => exact mul_nonneg ih (sub_nonneg.mpr (hf n).2)
  have hm : Antitone (wt y) := antitone_nat_of_succ_le fun n => by
    rw [wt]
    exact mul_le_of_le_one_right (hp n) (by linarith [(hf n).1])
  exact ⟨hp, hm, fun n => hm (Nat.zero_le n)⟩

lemma wt_tail (t : ℕ → ℂ) (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n)
    (hw : Antitone w) (hw1 : ∀ n, w n ≤ 1) (m : ℕ) (e : ℝ) (he : 0 ≤ e)
    (h : ∀ n ≥ m, ‖ps t n - ps t m‖ ≤ e) (n : ℕ) (hmn : m ≤ n) :
    ‖ps (fun i => w i • t i) n - ps (fun i => w i • t i) m‖ ≤ e := by
  let R := ps (fun i => w i • t i)
  let P := fun n => ps t n - ps t m
  let E := fun n => R n - R m - w n • P n
  have hR (n : ℕ) : R (n + 1) = R n + w n • t n := ps_succ _ _
  have hP (n : ℕ) : P (n + 1) = P n + t n := by dsimp [P]; rw [ps_succ]; abel
  have hE (n : ℕ) : E (n + 1) = E n + (w n - w (n + 1)) • P (n + 1) := by
    dsimp only [E]
    rw [hR, hP, sub_smul]
    simp only [smul_add]
    abel
  have hb (n : ℕ) (hn : m ≤ n) : ‖E n‖ ≤ (w m - w n) * e := by
    induction n, hn using Nat.le_induction with
    | base => simp [E, P]
    | succ n hn ih =>
      rw [hE]
      have ha := norm_add_le (E n) ((w n - w (n + 1)) • P (n + 1))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hw (Nat.le_succ n)))] at ha
      have hc : (w n - w (n + 1)) * ‖P (n + 1)‖ ≤ (w n - w (n + 1)) * e :=
        mul_le_mul_of_nonneg_left (h (n + 1) (by omega)) (sub_nonneg.mpr (hw (Nat.le_succ n)))
      linarith only [ha, ih, hc]
  change ‖R n - R m‖ ≤ e
  rw [show R n - R m = E n + w n • P n by simp [E]]
  have ha := norm_add_le (E n) (w n • P n)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 n)] at ha
  have hc := mul_le_mul_of_nonneg_left (h n hmn) (hw0 n)
  change w n * ‖P n‖ ≤ w n * e at hc
  have hd := mul_le_mul_of_nonneg_right (hw1 m) he
  linarith only [ha, hc, hd, hb n hmn]

noncomputable def weighted (t : ℕ → ℂ) (N : ℕ) (y : ℝ) : ℂ :=
  ps (fun i => wt y i • t i) N

lemma weighted_cont (t : ℕ → ℂ) (N : ℕ) : Continuous (weighted t N) := by
  unfold weighted ps
  exact continuous_finsetSum _ (fun i _ => (wt_cont i).smul continuous_const)

lemma weighted_zero (t : ℕ → ℂ) (N : ℕ) : weighted t N 0 = ps t N := by
  simp [weighted, ps, wt_zero]

lemma uniform_tails {t : ℕ → ℂ} {v : ℂ} (ht : HasOrderedSum t v) (e : ℝ) (he : 0 < e) :
    ∃ m, dist (ps t m) v < e ∧ ∀ y ∈ Set.Ico (0 : ℝ) 1, ∀ n ≥ m,
      dist (weighted t n y) (weighted t m y) ≤ e := by
  change Tendsto (ps t) atTop (𝓝 v) at ht
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp ht (e/2) (by positivity)
  refine ⟨m, (hm m le_rfl).trans (by linarith), fun y hy n hn => ?_⟩
  obtain ⟨hp, ha, hb⟩ := wt_bounds hy
  rw [dist_eq_norm]
  exact wt_tail t (wt y) hp ha hb m e he.le (fun k hk => by
    rw [← dist_eq_norm]
    have hd := dist_triangle (ps t k) v (ps t m)
    rw [dist_comm v] at hd
    linarith only [hd, hm k hk, hm m le_rfl]) n hn

lemma weighted_exists {t : ℕ → ℂ} {v : ℂ} (ht : HasOrderedSum t v) {y : ℝ}
    (hy : y ∈ Set.Ico (0 : ℝ) 1) : ∃ z, Tendsto (fun N => weighted t N y) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro e he
  obtain ⟨m, _, hm⟩ := uniform_tails ht (e/2) (by positivity)
  exact ⟨m, fun n hn => (hm y hy n hn).trans_lt (by linarith)⟩

lemma weighted_limit {t : ℕ → ℂ} {v : ℂ} (ht : HasOrderedSum t v) (g : ℝ → ℂ)
    (hg : ∀ y ∈ Set.Ico (0 : ℝ) 1, Tendsto (fun N => weighted t N y) atTop (𝓝 (g y))) :
    Tendsto g (𝓝[Set.Ico (0 : ℝ) 1] 0) (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨m, hm, hu⟩ := uniform_tails ht (e/3) (by positivity)
  have hc : Tendsto (weighted t m) (𝓝[Set.Ico (0 : ℝ) 1] 0) (𝓝 (ps t m)) := by
    rw [← weighted_zero]
    exact (weighted_cont t m).continuousAt.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp hc (e/3) (by positivity)] with y hy hd
  have hb : dist (g y) (weighted t m y) ≤ e/3 := by
    apply le_of_tendsto ((hg y hy).dist tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hu y hy n hn
  linarith only [dist_triangle (g y) (weighted t m y) v,
    dist_triangle (weighted t m y) (ps t m) v, hb, hd, hm]

lemma derivative_rule (a : ℕ → ℂ) (v : ℂ) (h : HasNewtonSum (dividedCoeffs a) (-1) v) :
    ∃ r : ℝ, 0 < r ∧
      (∀ y ∈ Set.Ico (0 : ℝ) r, HasNewtonSum (antidifferenceCoeffs a) (y : ℂ)
        (newtonInverse (antidifferenceCoeffs a) (y : ℂ))) ∧
      HasDerivWithinAt (fun y : ℝ => newtonInverse (antidifferenceCoeffs a) (y : ℂ)) v
        (Set.Ico (0 : ℝ) r) 0 := by
  let t := fun n => (-1 : ℂ)^n * dividedCoeffs a n
  let g := fun y : ℝ => newtonInverse (dividedCoeffs a) ((y : ℂ) - 1)
  have ht : HasOrderedSum t v := by simpa only [HasNewtonSum, basis_neg] using h
  have he (y : ℝ) : ns (dividedCoeffs a) ((y : ℂ) - 1) = fun N => weighted t N y := by
    funext N
    unfold ns weighted ps
    apply Finset.sum_congr rfl
    intro n _
    change Ring.choose ((y : ℂ) - 1) n * dividedCoeffs a n = wt y n • t n
    rw [wt_basis, Complex.real_smul]
    dsimp [t]
    ring
  have hg (y : ℝ) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
      HasNewtonSum (dividedCoeffs a) ((y : ℂ) - 1) (g y) := by
    obtain ⟨z, hz⟩ := weighted_exists ht hy
    have hz' : HasNewtonSum (dividedCoeffs a) ((y : ℂ) - 1) z := by
      change Tendsto (ns (dividedCoeffs a) ((y : ℂ) - 1)) atTop (𝓝 z)
      rwa [he]
    dsimp only [g]
    rwa [inverse_eq hz']
  have hb (y : ℝ) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
      HasNewtonSum (antidifferenceCoeffs a) (y : ℂ) ((y : ℂ) * g y) := by
    simpa only [sub_add_cancel] using divide_forward (hg y hy)
  refine ⟨1, zero_lt_one, fun y hy => ?_, ?_⟩
  · rw [inverse_eq (hb y hy)]
    exact hb y hy
  · have hlim := weighted_limit ht g (fun y hy => by
      rw [← he]
      exact hg y hy)
    rw [hasDerivWithinAt_iff_tendsto_slope]
    apply (hlim.mono_left (nhdsWithin_mono _ Set.sdiff_subset)).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := by simpa using hy.2
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0
    simp only [slope, sub_zero, Complex.ofReal_zero, inverse_eq (at_zero a), inverse_eq (hb y hy.1)]
    change g y = y⁻¹ • ((y : ℂ) * g y - 0)
    rw [sub_zero, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hyc, one_mul]

end NewtonProof

open NewtonProof

theorem OMA.solution : type_of% @OMA.S_mo_192201.main := by
  have hs (f : ℂ → ℂ) (v : ℂ) (h : HasOrderedSum (alternatingTerm f) v) :
      HasNewtonSum (dividedCoeffs (newtonCoeff f)) (-1) v := by
    simpa only [HasNewtonSum, coeff_alt] using h
  refine ⟨⟨coeff_add, coeff_mul, coeff_diff, ?_⟩, ?_, ?_⟩
  · intro f
    dsimp only
    exact ⟨inverse_eq (at_zero _), fun m => ⟨at_nat_coeff f m, at_nat_diff f m⟩,
      fun _ _ _ => diff_sum, divide_sum _, coeff_alt f, derivative_rule _⟩
  · intro s _ f v hv _
    exact hs f v hv
  · intro z _ f v hv
    exact hs f v hv
