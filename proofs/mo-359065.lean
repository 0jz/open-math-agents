import OMAStatements.S_mo_359065

open Filter OMA.S_mo_359065
open scoped Topology BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359065.main) := by
  intro hmain
  have hε_tend : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hm_tend : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (div_self hn_ne).symm
  obtain ⟨C, _, h_ev⟩ :=
    hmain (1 / 2) (by norm_num) (by norm_num) (fun _ => 0) (fun n => n)
      (fun _ => by norm_num) hε_tend hm_tend
  rw [eventually_atTop] at h_ev
  obtain ⟨N, hN⟩ := h_ev
  let n : ℕ := max N 1
  have hn_ge_N : N ≤ n := le_max_left N 1
  have hn_pos : 1 ≤ n := le_max_right N 1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_ineq := hN n hn_ge_N
  have h_rhs0 : C * (|(n : ℝ) / n - 1| + |(0 : ℝ)|) = 0 := by
    rw [div_self hn_ne, sub_self, abs_zero, add_zero, mul_zero]
  rw [h_rhs0] at h_ineq
  have h_mean_eq : mean n n (1 / 2) 0 / n = 1 / 2 := by
    have h_abs0 : |mean n n (1 / 2) 0 / n - (1 - 1 / 2)| = 0 :=
      le_antisymm h_ineq (abs_nonneg _)
    rw [abs_eq_zero] at h_abs0
    linarith
  let w : ℕ → ℝ := fun k => weight n n k (1 / 2) 0
  have hw_nonneg : ∀ k, 0 ≤ w k := by
    intro k
    dsimp [w, weight]
    split_ifs <;> positivity
  have hw_n_pos : 0 < w n := by
    dsimp [w, weight]
    rw [if_pos le_rfl, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
      Nat.descFactorial_self]
    have h1 : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
    rw [h1, one_pow, mul_one, Nat.cast_one, one_mul]
    exact Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h_sum_w_pos : 0 < ∑ k ∈ Finset.range (n + 1), w k := by
    refine lt_of_lt_of_le hw_n_pos ?_
    exact Finset.single_le_sum (fun k _ => hw_nonneg k) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have h_first_moment :
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) * w k =
        ((n : ℝ) / 2) * ∑ k ∈ Finset.range (n + 1), w k := by
    have h_mean_def :
        mean n n (1 / 2) 0 =
          (∑ k ∈ Finset.range (n + 1), (k : ℝ) * w k) /
            (∑ k ∈ Finset.range (n + 1), w k) := rfl
    rw [h_mean_def, div_div, div_eq_iff (mul_ne_zero h_sum_w_pos.ne' hn_ne)] at h_mean_eq
    linarith
  have h_step : ∀ j ∈ Finset.range n,
      ((n : ℝ) / 2) * (((j + 1 : ℕ) : ℝ) * w (j + 1)) = ((n : ℝ) - j) ^ 2 * w j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj1_le : j + 1 ≤ n := hj
    have hj_le : j ≤ n := Nat.le_of_lt hj
    dsimp [w, weight]
    rw [if_pos hj1_le, if_pos hj_le]
    have h_one : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
    have h_half : ((n : ℝ) * (1 / 2 + 0)) = (n : ℝ) / 2 := by ring
    rw [h_one, one_pow, one_pow, mul_one, mul_one, h_half]
    have h_choose : (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (n.choose j : ℝ) * ((n : ℝ) - j) := by
      have hc := Nat.choose_succ_right_eq n j
      have hcR := congrArg (Nat.cast : ℕ → ℝ) hc
      push_cast [Nat.cast_sub hj_le] at hcR
      simpa using hcR
    have h_desc : (n.descFactorial (j + 1) : ℝ) =
        ((n : ℝ) - j) * (n.descFactorial j : ℝ) := by
      have hd := Nat.descFactorial_succ n j
      have hdR := congrArg (Nat.cast : ℕ → ℝ) hd
      push_cast [Nat.cast_sub hj_le] at hdR
      exact hdR
    have h_pow : ((n : ℝ) / 2) ^ (n - j) =
        ((n : ℝ) / 2) * ((n : ℝ) / 2) ^ (n - (j + 1)) := by
      have hexp : n - j = (n - (j + 1)) + 1 := by omega
      rw [hexp, pow_succ']
    calc ((n : ℝ) / 2) * (((j + 1 : ℕ) : ℝ) *
            ((n.choose (j + 1) : ℝ) * (n.descFactorial (j + 1) : ℝ) *
              ((n : ℝ) / 2) ^ (n - (j + 1))))
        = ((n : ℝ) / 2) *
            (((n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
              (n.descFactorial (j + 1) : ℝ) * ((n : ℝ) / 2) ^ (n - (j + 1))) := by ring
      _ = ((n : ℝ) / 2) *
            (((n.choose j : ℝ) * ((n : ℝ) - j)) *
              (((n : ℝ) - j) * (n.descFactorial j : ℝ)) *
              ((n : ℝ) / 2) ^ (n - (j + 1))) := by rw [h_choose, h_desc]
      _ = ((n : ℝ) - j) ^ 2 *
            ((n.choose j : ℝ) * (n.descFactorial j : ℝ) *
              (((n : ℝ) / 2) * ((n : ℝ) / 2) ^ (n - (j + 1)))) := by ring
      _ = ((n : ℝ) - j) ^ 2 *
            ((n.choose j : ℝ) * (n.descFactorial j : ℝ) * ((n : ℝ) / 2) ^ (n - j)) := by
          rw [← h_pow]
  have h_second_moment :
      ((n : ℝ) / 2) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * w k =
        ∑ k ∈ Finset.range (n + 1), ((n : ℝ) - k) ^ 2 * w k := by
    have h_lhs : ∑ k ∈ Finset.range (n + 1), (k : ℝ) * w k =
        ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) * w (j + 1) := by
      rw [Finset.sum_range_succ']
      simp
    have h_rhs : ∑ k ∈ Finset.range (n + 1), ((n : ℝ) - k) ^ 2 * w k =
        ∑ j ∈ Finset.range n, ((n : ℝ) - j) ^ 2 * w j := by
      rw [Finset.sum_range_succ]
      simp
    rw [h_lhs, h_rhs, Finset.mul_sum]
    exact Finset.sum_congr rfl h_step
  have h_var_eq :
      ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - (n : ℝ) / 2) ^ 2 * w k = 0 := by
    have h_expand :
        ∑ k ∈ Finset.range (n + 1), ((n : ℝ) - k) ^ 2 * w k =
          (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - (n : ℝ) / 2) ^ 2 * w k) +
            (n : ℝ) * (((n : ℝ) / 2) * (∑ k ∈ Finset.range (n + 1), w k) -
              ∑ k ∈ Finset.range (n + 1), (k : ℝ) * w k) +
            ((n : ℝ) / 2) ^ 2 * ∑ k ∈ Finset.range (n + 1), w k := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h_first_moment, sub_self, mul_zero, add_zero] at h_expand
    rw [← h_second_moment, h_first_moment] at h_expand
    linarith
  have h_var_pos : 0 < ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - (n : ℝ) / 2) ^ 2 * w k := by
    have hn_mem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have h_term_pos : 0 < ((n : ℝ) - (n : ℝ) / 2) ^ 2 * w n := by
      have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have h_sq_pos : 0 < ((n : ℝ) - (n : ℝ) / 2) ^ 2 := by
        rw [show (n : ℝ) - (n : ℝ) / 2 = (n : ℝ) / 2 by ring]
        positivity
      exact mul_pos h_sq_pos hw_n_pos
    have h_le : ((n : ℝ) - (n : ℝ) / 2) ^ 2 * w n ≤
        ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - (n : ℝ) / 2) ^ 2 * w k :=
      Finset.single_le_sum (f := fun k : ℕ => ((k : ℝ) - (n : ℝ) / 2) ^ 2 * w k)
        (fun k _ => mul_nonneg (sq_nonneg _) (hw_nonneg k)) hn_mem
    exact lt_of_lt_of_le h_term_pos h_le
  linarith
