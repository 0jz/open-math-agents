import OMAStatements.S_mo_166285

open Filter
open scoped Topology

private lemma tail_term_le (a : ℕ → ℝ) (n : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hbd : ∀ k > n, |a k| * (2 * r) ^ k ≤ 1) (k : ℕ) :
    ‖a (k + (n + 1)) * r ^ (k + (n + 1))‖ ≤ (1 / 2 : ℝ) ^ (k + (n + 1)) := by
  have hr_abs : |r ^ (k + (n + 1))| = r ^ (k + (n + 1)) := abs_of_nonneg (pow_nonneg hr _)
  rw [Real.norm_eq_abs, abs_mul, hr_abs]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + (n + 1)) := by positivity
  have hmul : |a (k + (n + 1))| * r ^ (k + (n + 1)) * (2 : ℝ) ^ (k + (n + 1)) ≤ 1 := by
    calc |a (k + (n + 1))| * r ^ (k + (n + 1)) * (2 : ℝ) ^ (k + (n + 1))
        = |a (k + (n + 1))| * (2 * r) ^ (k + (n + 1)) := by rw [mul_pow]; ring
      _ ≤ 1 := hbd (k + (n + 1)) (by omega)
  calc |a (k + (n + 1))| * r ^ (k + (n + 1))
      ≤ 1 / (2 : ℝ) ^ (k + (n + 1)) := (le_div_iff₀ hpos).mpr hmul
    _ = (1 / 2 : ℝ) ^ (k + (n + 1)) := by simp [one_div]

private lemma tail_geo_sum (n : ℕ) :
    ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + (n + 1)) = (1 / 2 : ℝ) ^ n := by
  have hgeo_summ : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hfac : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + (n + 1))) =
      fun k => (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ k := by
    ext k; rw [pow_add, mul_comm]
  rw [hfac, hgeo_summ.tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have hhalf : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  rw [hhalf, pow_succ]
  ring

private lemma tail_bound (a : ℕ → ℝ) (n : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hbd : ∀ k > n, |a k| * (2 * r) ^ k ≤ 1)
    (hs : Summable fun k => a k * r ^ k) :
    ‖(∑ k ∈ Finset.range (n + 1), a k * r ^ k) - ∑' k, a k * r ^ k‖ ≤ (1 / 2 : ℝ) ^ n := by
  have hsplit : (∑ k ∈ Finset.range (n + 1), a k * r ^ k) +
      ∑' k, a (k + (n + 1)) * r ^ (k + (n + 1)) = ∑' k, a k * r ^ k :=
    hs.sum_add_tsum_nat_add (n + 1)
  have hdiff : (∑ k ∈ Finset.range (n + 1), a k * r ^ k) - ∑' k, a k * r ^ k =
      -(∑' k, a (k + (n + 1)) * r ^ (k + (n + 1))) := by linarith
  rw [hdiff, norm_neg]
  have hsum1 : Summable (fun k => a (k + (n + 1)) * r ^ (k + (n + 1))) :=
    (summable_nat_add_iff (f := fun k => a k * r ^ k) (n + 1)).mpr hs
  have hsum2 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + (n + 1))) := by
    have hfac : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + (n + 1))) =
        fun k => (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [pow_add, mul_comm]
    rw [hfac]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h_le1 : ‖∑' k, a (k + (n + 1)) * r ^ (k + (n + 1))‖ ≤
      ∑' k, ‖a (k + (n + 1)) * r ^ (k + (n + 1))‖ :=
    norm_tsum_le_tsum_norm hsum1.norm
  have h_le2 : ∑' k, ‖a (k + (n + 1)) * r ^ (k + (n + 1))‖ ≤
      ∑' k, (1 / 2 : ℝ) ^ (k + (n + 1)) :=
    hsum1.norm.tsum_le_tsum (tail_term_le a n r hr hbd) hsum2
  rw [tail_geo_sum n] at h_le2
  exact le_trans h_le1 h_le2

theorem OMA.solution : type_of% @OMA.S_mo_166285.main := by
  classical
  intro a L ha hL
  have h_rad_prop : ∀ n : ℕ, ∀ k > n,
      |a k| * (2 * (OMA.S_mo_166285.radius a n : ℝ)) ^ k ≤ 1 := by
    intro n
    unfold OMA.S_mo_166285.radius
    set s := (Finset.range (n + 1)).filter fun (r : ℕ) =>
      ∀ k > n, |a k| * (2 * (r : ℝ)) ^ k ≤ 1
    have h0 : 0 ∈ s := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.zero_lt_succ n, fun k hk => ?_⟩
      have hk0 : k ≠ 0 := by omega
      simp [zero_pow hk0]
    obtain ⟨r, hr, hsup⟩ := Finset.exists_mem_eq_sup s ⟨0, h0⟩ id
    intro k hk
    change |a k| * (2 * ((s.sup id : ℕ) : ℝ)) ^ k ≤ 1
    rw [hsup]
    exact (Finset.mem_filter.mp hr).2 k hk
  have h_rad : Tendsto (OMA.S_mo_166285.radius a) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    have h_summ : Tendsto (fun k => a k * (2 * (R : ℝ)) ^ k) atTop (𝓝 0) :=
      (ha (2 * (R : ℝ))).tendsto_atTop_zero
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_summ) 1 zero_lt_one
    refine ⟨max N R, fun n hn => ?_⟩
    unfold OMA.S_mo_166285.radius
    refine Finset.le_sup (f := id) ?_
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, fun k hk => ?_⟩
    have hnk := (hN k (by omega)).le
    have hpow : |(2 * (R : ℝ)) ^ k| = (2 * (R : ℝ)) ^ k :=
      abs_of_nonneg (pow_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg R)) k)
    rwa [Real.dist_eq, sub_zero, abs_mul, hpow] at hnk
  have h_series : Tendsto (fun n => ∑' k, a k * (OMA.S_mo_166285.radius a n : ℝ) ^ k)
      atTop (𝓝 L) :=
    hL.comp (tendsto_natCast_atTop_atTop.comp h_rad)
  have h_diff_bound : ∀ n : ℕ,
      ‖OMA.S_mo_166285.approximation a n - ∑' k, a k * (OMA.S_mo_166285.radius a n : ℝ) ^ k‖ ≤
        (1 / 2 : ℝ) ^ n := fun n =>
    tail_bound a n (OMA.S_mo_166285.radius a n : ℝ) (Nat.cast_nonneg _)
      (h_rad_prop n) (ha _)
  have h_diff_zero : Tendsto (fun n =>
      OMA.S_mo_166285.approximation a n - ∑' k, a k * (OMA.S_mo_166285.radius a n : ℝ) ^ k)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) h_diff_bound
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have h_sum := h_diff_zero.add h_series
  rw [zero_add] at h_sum
  refine h_sum.congr (fun n => ?_)
  ring
