import OMAStatements.S_arxiv_2306_12308
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_12308.main := by
  intro M t hM ht hexp
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ t = s ^ 2 :=
    ⟨Real.sqrt t, Real.sqrt_nonneg t, (Real.sq_sqrt ht).symm⟩
  rw [Real.sqrt_sq hs0, Real.log_pow]
  push_cast
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  rcases hs0.eq_or_lt with rfl | hspos
  · norm_num; nlinarith
  rcases le_or_gt s 4 with h4 | h4
  · have hL : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hspos
    nlinarith [mul_le_mul_of_nonneg_left hL (sq_nonneg s),
      mul_nonneg (sq_nonneg (s - 1)) (by nlinarith : (0:ℝ) ≤ 9 * M ^ 2 - 2 * s - 1)]
  rcases le_or_gt s 18 with h18 | h18
  · have he : (18:ℝ) ≤ Real.exp 3 := by
      have h1 := Real.exp_one_gt_d9
      have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      have h3 : (2.7:ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      norm_num at h3 ⊢; linarith
    have hL : Real.log s ≤ 3 := (Real.log_le_iff_le_exp hspos).mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hL (sq_nonneg s),
      mul_nonneg (by linarith : (0:ℝ) ≤ s - 4) (by linarith : (0:ℝ) ≤ 4 * s - 2),
      mul_nonneg (by linarith : (0:ℝ) ≤ M ^ 2 - 1) (sq_nonneg (s - 1))]
  · have hL : Real.log (s ^ 2) ≤ 8 * M ^ 2 :=
      (Real.log_le_iff_le_exp (by positivity)).mpr hexp
    rw [Real.log_pow] at hL
    push_cast at hL
    nlinarith [mul_le_mul_of_nonneg_left hL (sq_nonneg s),
      mul_nonneg (sq_nonneg M) (by nlinarith : (0:ℝ) ≤ s ^ 2 - 18 * s + 9)]
