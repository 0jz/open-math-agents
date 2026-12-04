import OMAReductions.R_oeis_a348319_R1
import Mathlib

-- Step oeis-a348319.R1.H1: the box n <= 10, k <= 6, checked by kernel computation of the digits.

open OMA.S_oeis_a348319 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a348319_R1.H1 := by
  have h : ∀ n < 11, ∀ k < 7, 1 < n → 5 ≤ k → ¬ IsDecimalPalindrome (n ^ k) := by
    unfold IsDecimalPalindrome
    decide +kernel
  intro n k h1 h2 h3 h4
  exact h n (by omega) k (by omega) h1 h2
