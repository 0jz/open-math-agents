import OMAStatements.S_arxiv_2103_02115
import Mathlib

open OMA.S_arxiv_2103_02115

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_02115.main := by
  intro k t n hk h
  have hd : (1:ℝ) ≤ 4 * (n:ℝ) - (t:ℝ)^2 := by exact_mod_cast (show (1:ℤ) ≤ 4*(n:ℤ)-t^2 by omega)
  let d := Real.sqrt (4*(n:ℝ)-(t:ℝ)^2)
  have ds : d^2 = 4*(n:ℝ)-(t:ℝ)^2 := Real.sq_sqrt (by linarith)
  have dp : 0 ≤ d := Real.sqrt_nonneg _
  have dd : 1 ≤ d := by nlinarith
  have hn : (0:ℝ) < n := by nlinarith [sq_nonneg (t:ℝ)]
  have nr (s : ℝ) (hs : s^2 = 1) : ‖quadraticRoot t n s‖ = Real.sqrt n := by
    rw [Complex.norm_def]
    congr 1
    change ((t:ℝ)/2)*((t:ℝ)/2)+(s*d/2)*(s*d/2) = n
    linear_combination ds / 4 + d^2 * hs / 4
  have den : ‖quadraticRoot t n 1 - quadraticRoot t n (-1)‖ = d := by
    rw [Complex.norm_def, ← Real.sqrt_sq dp]
    congr 1
    change ((t:ℝ)/2-(t:ℝ)/2)*((t:ℝ)/2-(t:ℝ)/2)+(1*d/2-(-1)*d/2)*(1*d/2-(-1)*d/2) = d^2
    ring
  unfold traceFactor
  rw [norm_div, den]
  calc
    _ ≤ (‖quadraticRoot t n 1 ^ (k-1)‖ + ‖quadraticRoot t n (-1) ^ (k-1)‖) / d := div_le_div_of_nonneg_right (norm_sub_le ..) dp
    _ ≤ 2 * (Real.sqrt n)^(k-1) := by rw [norm_pow, norm_pow, nr 1 (by norm_num), nr (-1) (by norm_num), div_le_iff₀ (by linarith : 0 < d)]; nlinarith [mul_nonneg (pow_nonneg (Real.sqrt_nonneg (n:ℝ)) (k-1)) (sub_nonneg.mpr dd)]
    _ < _ := by
      have e : ((k:ℝ)-1)/2 = (1/2:ℝ)*((k-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
      rw [e, Real.rpow_mul (by positivity), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (Real.sqrt_lt_sqrt hn.le (by linarith)) (Real.sqrt_nonneg _) (by omega)) (by norm_num)
