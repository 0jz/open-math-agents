import OMAReductions.R_oeis_a120934_R1

-- Step oeis-a120934.R1.H1: hypothesis H1 of reduction oeis-a120934.R1
-- Witnesses p = 2, 11, 457 (floor of log p is 0, 2, 6), giving counts 1, 2, 3.

open OMA.S_oeis_a120934 in
theorem OMA.solution : OMA.R_oeis_a120934_R1.H1 := by
  show ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∃ p : ℕ, Nat.Prime p ∧ primesInLogInterval p = n
  have e1 := Real.exp_one_lt_d9
  have e2 := Real.exp_one_gt_d9
  have fl : ∀ (p k : ℕ), Real.exp k ≤ p → (p : ℝ) < Real.exp (k+1) → 0 < p →
      Nat.floor (Real.log (p : ℝ)) = k := by
    intro p k h1 h2 hp
    have hp' : (0:ℝ) < p := by exact_mod_cast hp
    rw [Nat.floor_eq_iff (Real.log_nonneg (by exact_mod_cast hp))]
    constructor
    · rw [Real.le_log_iff_exp_le hp']; exact h1
    · rw [Real.log_lt_iff_lt_exp hp']; exact h2
  have ex : ∀ k : ℕ, Real.exp k = Real.exp 1 ^ k := by
    intro k; rw [← Real.exp_nat_mul]; ring_nf
  have ex1 : ∀ k : ℕ, Real.exp ((k:ℝ)+1) = Real.exp 1 ^ (k+1) := by
    intro k; rw [← ex]; push_cast; ring_nf
  intro n h1 h3
  interval_cases n
  · refine ⟨2, by norm_num, ?_⟩
    unfold primesInLogInterval
    rw [fl 2 0 (by rw [ex]; norm_num) (by rw [ex1]; push_cast; nlinarith) (by norm_num)]
    decide
  · refine ⟨11, by norm_num, ?_⟩
    unfold primesInLogInterval
    rw [fl 11 2 (by rw [ex]; push_cast; nlinarith [pow_le_pow_left₀ (by positivity) e1.le 2]) (by rw [ex1]; push_cast; nlinarith [pow_le_pow_left₀ (by positivity) e2.le 3]) (by norm_num)]
    decide
  · refine ⟨457, by norm_num, ?_⟩
    unfold primesInLogInterval
    rw [fl 457 6 (by rw [ex]; push_cast; nlinarith [pow_le_pow_left₀ (by positivity) e1.le 6]) (by rw [ex1]; push_cast; nlinarith [pow_le_pow_left₀ (by positivity) e2.le 7]) (by norm_num)]
    decide +kernel
