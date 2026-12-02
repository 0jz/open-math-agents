import OMAStatements.S_mo_437442
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_437442.main := by
  intro h
  apply Nat.Primes.not_summable_one_div
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : 1 < Real.exp 1 := by
    have := Real.add_one_le_exp (1:ℝ); linarith
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) (h.mul_left (Real.exp 1 / Real.log 2))
  · have : (0:ℝ) ≤ (p:ℝ) := by positivity
    positivity
  · have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast p.2.two_le
    have hp : (0:ℝ) < (p:ℝ) := by linarith
    set z := Real.exp 1 * (p:ℝ) with hz
    have hz1 : 1 ≤ z := by nlinarith
    have hs1 : 1 ≤ Real.sqrt z := by rw [Real.one_le_sqrt]; exact hz1
    have hsz : Real.sqrt z ≤ z := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    set y := 1 / Real.sqrt z with hy
    have hy0 : 0 < y := by positivity
    have hy1 : y < 1 := by
      rw [hy, div_lt_one (by linarith)]
      have : Real.sqrt z ≠ 1 := by
        intro h1
        have := Real.sq_sqrt (show (0:ℝ) ≤ z by linarith)
        rw [h1] at this; nlinarith
      exact lt_of_le_of_ne hs1 (Ne.symm this)
    have hlog : Real.log (1 - y) ≤ -y := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 - y by linarith); linarith
    have hly : 1 / z ≤ y := by
      rw [hy]; exact one_div_le_one_div_of_le (by linarith) hsz
    have hlp : Real.log 2 ≤ Real.log (p:ℝ) := Real.log_le_log (by norm_num) hp2
    have key : y * Real.log 2 ≤ -Real.log (1 - y) * Real.log (p:ℝ) := by
      have : y * Real.log 2 ≤ y * Real.log (p:ℝ) := by nlinarith
      nlinarith
    have key2 : Real.log 2 / z ≤ -Real.log (1 - y) * Real.log (p:ℝ) := by
      have : Real.log 2 / z = (1/z) * Real.log 2 := by ring
      rw [this]; nlinarith
    have hzpos : 0 < z := by linarith
    have : 1 / (p:ℝ) = Real.exp 1 / Real.log 2 * (Real.log 2 / z) := by
      rw [hz]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left key2 (by positivity)
