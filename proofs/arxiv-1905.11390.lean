import OMAStatements.S_arxiv_1905_11390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_11390.main := by
  intro q t γ hq ht hγ
  push Not
  set x : ℝ := (q : ℝ) ^ t
  set y : ℝ := (q : ℝ) ^ (γ * t)
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq2 : (q : ℝ) ^ 2 ≤ x := pow_le_pow_right₀ (by linarith) ht
  have hx4 : 4 ≤ x := by nlinarith
  have hqx : (q : ℝ) + 1 < x := by nlinarith
  have hxy : x ^ 3 ≤ y := by
    have hy : y = x ^ γ := by
      change (q : ℝ) ^ (γ * t) = ((q : ℝ) ^ t) ^ γ
      rw [← pow_mul, mul_comm]
    rw [hy]
    exact pow_le_pow_right₀ (by linarith) hγ
  have hpow : (q : ℝ) ^ (γ * t + t) = y * x := pow_add (q : ℝ) (γ * t) t
  rw [hpow]
  have h1 : (x - q - 1) ^ 2 < x ^ 2 := by nlinarith
  have h2 : y ^ 2 < (y + x - q - 1) ^ 2 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < x) 3]
  have hy_pos : 0 < y := by nlinarith [pow_pos (by linarith : (0 : ℝ) < x) 3]
  have hx2_le_y : x ^ 2 ≤ y := by nlinarith [sq_nonneg x]
  have hkey : 9 * x ^ 2 + 9 * (x + 1) * (y * x) < 8 * y ^ 2 := by
    have h8 : 8 * x ^ 3 * y ≤ 8 * y ^ 2 := by nlinarith
    have hpoly : 9 + 9 * (x + 1) * x < 8 * x ^ 3 := by nlinarith [sq_nonneg (x - 4)]
    have hmul : (9 + 9 * (x + 1) * x) * y < 8 * x ^ 3 * y :=
      mul_lt_mul_of_pos_right hpoly hy_pos
    nlinarith
  linarith
