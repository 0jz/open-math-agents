import OMAReductions.R_oeis_a339676_R1
import Mathlib

-- Step oeis-a339676.R1.H1: the box 2 <= n <= 25, 5 <= k <= 10, checked by kernel computation of the digits.

open OMA.S_oeis_a339676 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a339676_R1.H1 := by
  have h : ∀ n < 26, ∀ k < 11, 2 ≤ n → 5 ≤ k → ¬ IsPalindrome (n ^ k) := by
    unfold IsPalindrome
    decide +kernel
  intro n h1 h2 k h3 h4
  exact h n (by omega) k (by omega) h1 h3
