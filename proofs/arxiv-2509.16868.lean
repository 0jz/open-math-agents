import OMAStatements.S_arxiv_2509_16868
import Mathlib

private lemma cross_bound (a : ℤ → ℝ) (hn : ∀ i, 0 ≤ a i)
    (hl : ∀ i, a (i-1) * a (i+1) ≤ a i ^ 2)
    (hz : ∀ i j k : ℤ, i < j → j < k → a i ≠ 0 → a k ≠ 0 → a j ≠ 0)
    (x : ℤ) (n : ℕ) : a x * a (x+n+1) ≤ a (x+1) * a (x+n) := by
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    push_cast
    let y := x + (n : ℤ) + 1
    rw [← add_assoc x (n : ℤ) 1]
    change a x * a (y+1) ≤ a (x+1) * a y
    by_cases hx : a x = 0
    · rw [hx, zero_mul]; exact mul_nonneg (hn _) (hn _)
    by_cases he : a (y+1) = 0
    · rw [he, mul_zero]; exact mul_nonneg (hn _) (hn _)
    have hy : 0 < a y := lt_of_le_of_ne (hn _) (Ne.symm (hz x y (y+1) (by dsimp [y]; omega) (by omega) hx he))
    have hp : 0 < a (x+n) := by
      by_cases h : n = 0
      · simpa [h] using lt_of_le_of_ne (hn x) (Ne.symm hx)
      · exact lt_of_le_of_ne (hn _) (Ne.symm (hz x (x+n) (y+1) (by omega) (by dsimp [y]; omega) hx he))
    have hl' := hl y
    rw [show y-1 = x+n by dsimp [y]; omega] at hl'
    apply (mul_le_mul_iff_left₀ hp).mp
    calc
      a x * a (y+1) * a (x+n) = a x * (a (x+n) * a (y+1)) := by ring
      _ ≤ a x * a y ^ 2 := mul_le_mul_of_nonneg_left hl' (hn _)
      _ = (a x * a y) * a y := by ring
      _ ≤ (a (x+1) * a (x+n)) * a y := mul_le_mul_of_nonneg_right ih hy.le
      _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_16868.main := by
  intro a hn hl hz i k
  have h (n : ℕ) : a (i-n) * a (i+n) ≤ a i ^ 2 := by
    induction n with
    | zero => simp [pow_two]
    | succ n ih =>
      have hc := cross_bound a hn hl hz (i-(n+1 : ℕ)) (2*n+1)
      push_cast at hc ⊢
      convert hc.trans (show a (i-((n:ℤ)+1)+1) * a (i-((n:ℤ)+1)+(2*n+1)) ≤ a i ^ 2 by convert ih using 2 <;> congr 1 <;> omega) using 2 <;> congr 1 <;> omega
  cases k with
  | ofNat n => exact h n
  | negSucc n => simpa [Int.negSucc_eq, sub_neg_eq_add, sub_eq_add_neg, mul_comm] using h (n+1)
