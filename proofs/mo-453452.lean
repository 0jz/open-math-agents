import OMAStatements.S_mo_453452

open OMA.S_mo_453452 Filter

private lemma coeff_pow_prime {p : ℕ} (hp : p.Prime) (f : PowerSeries (ZMod p)) (k : ℕ) :
    (f ^ p).coeff k = if p ∣ k then f.coeff (k / p) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let P := f.trunc (k + 1)
  have htrunc : (f ^ p).coeff k = (P ^ p).coeff k := by
    have h1 := PowerSeries.coeff_trunc k (k + 1) (f ^ p)
    rw [if_pos (Nat.lt_succ_self k)] at h1
    rw [← h1, ← PowerSeries.trunc_trunc_pow f (k + 1) p, ← Polynomial.coe_pow]
    have h2 := PowerSeries.coeff_trunc k (k + 1) (((P ^ p : Polynomial (ZMod p)) : PowerSeries (ZMod p)))
    rw [if_pos (Nat.lt_succ_self k), Polynomial.coeff_coe] at h2
    exact h2
  rw [htrunc]
  have hdeg : P.natDegree < k + 1 := by
    refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_)
    rw [PowerSeries.coeff_trunc, if_neg (by omega)]
  have hsum : P = ∑ i ∈ Finset.range (k + 1), Polynomial.C (f.coeff i) * Polynomial.X ^ i := by
    rw [P.as_sum_range_C_mul_X_pow' hdeg]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [PowerSeries.coeff_trunc, if_pos hi]
  rw [hsum, sum_pow_char]
  simp only [mul_pow, ← Polynomial.C_pow, ZMod.pow_card, ← pow_mul]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hdiv
  · have hq : k / p ∈ Finset.range (k + 1) := by
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_self k p)
    rw [Finset.sum_eq_single (k / p)]
    · rw [if_pos (Nat.div_mul_cancel hdiv).symm]
    · intro i _ hne
      rw [if_neg]
      intro heq
      apply hne
      rw [heq, Nat.mul_div_cancel _ hp.pos]
    · intro hnot
      exact (hnot hq).elim
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    intro heq
    exact hdiv ⟨i, by rw [heq, mul_comm]⟩

theorem OMA.solution : type_of% @OMA.S_mo_453452.main := by
  intro p hp f g hf _ hg
  have hcoeff : ∀ k : ℕ, (f * g).coeff k = f.coeff (k / p) := by
    intro k
    have hfg : f * g = (∑ j ∈ Finset.range p, PowerSeries.X ^ j) * f ^ p := by
      rw [hg, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hp.one_le]
    rw [hfg, Finset.sum_mul, map_sum]
    have hsub_mod : k - k % p = p * (k / p) := by
      have := Nat.div_add_mod k p
      omega
    have hterm : ∀ j ∈ Finset.range p,
        (PowerSeries.X ^ j * f ^ p).coeff k =
          if j = k % p then f.coeff (k / p) else 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [PowerSeries.coeff_X_pow_mul']
      by_cases hjk : j ≤ k
      · rw [if_pos hjk]
        split_ifs with heq
        · rw [coeff_pow_prime hp]
          have hdiv : p ∣ k - j := by
            rw [heq, hsub_mod]
            exact dvd_mul_right p (k / p)
          rw [if_pos hdiv, heq, hsub_mod, Nat.mul_div_right _ hp.pos]
        · rw [coeff_pow_prime hp, if_neg]
          rintro ⟨m, hm⟩
          apply heq
          have : k = p * m + j := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      · rw [if_neg hjk, if_neg]
        intro heq
        exact hjk (heq ▸ Nat.mod_le k p)
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      if_pos (Finset.mem_range.mpr (Nat.mod_lt k hp.pos))]
  intro a
  have hcount_eq : ∀ k : ℕ, countValue (f * g) a k =
      ∑ i ∈ Finset.range k, if f.coeff (i / p) = a then (1 : ℝ) else 0 := by
    intro k
    simp only [countValue, hcoeff]
  have hmul_sum : ∀ q : ℕ,
      (∑ i ∈ Finset.range (q * p), if f.coeff (i / p) = a then (1 : ℝ) else 0) =
        (p : ℝ) * countValue f a q := by
    intro q
    induction q with
    | zero => simp [countValue]
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have hblk : (∑ j ∈ Finset.range p,
          if f.coeff ((q * p + j) / p) = a then (1 : ℝ) else 0) =
          (p : ℝ) * (if f.coeff q = a then 1 else 0) := by
        have hdiv : ∀ j ∈ Finset.range p, (q * p + j) / p = q := fun j hj => by
          rw [Finset.mem_range] at hj
          rw [add_comm, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt hj, zero_add]
        rw [Finset.sum_congr rfl fun j hj => by rw [hdiv j hj]]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hblk]
      simp only [countValue, Finset.sum_range_succ, mul_add]
  have hdiv_tendsto : Tendsto (fun N : ℕ => N / p) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b * p, fun n hn => (Nat.le_div_iff_mul_le hp.pos).mpr hn⟩
  have hf_div : Tendsto (fun N : ℕ => countValue f a (N / p) / ((N / p : ℕ) : ℝ))
      atTop (nhds (1 / (p : ℝ))) := (hf a).comp hdiv_tendsto
  have hratio : Tendsto (fun N : ℕ => ((p : ℝ) * ((N / p : ℕ) : ℝ)) / (N : ℝ))
      atTop (nhds 1) := by
    have hlow : Tendsto (fun N : ℕ => 1 - (p : ℝ) / (N : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub
        (Tendsto.div_atTop (tendsto_const_nhds (x := (p : ℝ))) tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos, one_mul]
      have hle : N ≤ p * (N / p) + p := by
        have := Nat.div_add_mod N p
        have := Nat.mod_lt N hp.pos
        omega
      exact_mod_cast hle
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [div_le_one hNpos]
      exact_mod_cast (Nat.mul_div_le N p)
  have hlower_lim : Tendsto (fun N : ℕ => ((p : ℝ) * countValue f a (N / p)) / (N : ℝ))
      atTop (nhds (1 / (p : ℝ))) := by
    have hprod := hf_div.mul hratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop p] with N hN
    have hdiv_pos : (0 : ℝ) < ((N / p : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.div_pos hN hp.pos)
    field_simp [hdiv_pos.ne']
  have hupper_lim : Tendsto (fun N : ℕ => ((p : ℝ) * countValue f a (N / p) + (p : ℝ)) / (N : ℝ))
      atTop (nhds (1 / (p : ℝ))) := by
    have hadd := hlower_lim.add
      (Tendsto.div_atTop (tendsto_const_nhds (x := (p : ℝ))) tendsto_natCast_atTop_atTop)
    rw [add_zero] at hadd
    refine hadd.congr fun N => ?_
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [div_le_div_iff_of_pos_right hNpos, hcount_eq, ← hmul_sum (N / p)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.div_mul_le_self N p)) ?_
    intro i _ _
    split_ifs <;> norm_num
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [div_le_div_iff_of_pos_right hNpos, hcount_eq]
    have hsub : N ≤ (N / p + 1) * p := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N / p) p]
      have := Nat.div_add_mod N p
      have := Nat.mod_lt N hp.pos
      omega
    have h1 : (∑ i ∈ Finset.range N, if f.coeff (i / p) = a then (1 : ℝ) else 0) ≤
        ∑ i ∈ Finset.range ((N / p + 1) * p), if f.coeff (i / p) = a then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsub) ?_
      intro i _ _
      split_ifs <;> norm_num
    rw [hmul_sum (N / p + 1)] at h1
    simp only [countValue, Finset.sum_range_succ, mul_add] at h1 ⊢
    refine h1.trans ?_
    have hle1 : (if f.coeff (N / p) = a then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    nlinarith [show (0 : ℝ) ≤ p from Nat.cast_nonneg p]
