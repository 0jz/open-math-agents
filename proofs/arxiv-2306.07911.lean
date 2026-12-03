import OMAStatements.S_arxiv_2306_07911
import Mathlib

open Nat OMA.S_arxiv_2306_07911

private lemma fac (n : ℕ) : (2*n).factorial = ((2*n-1).doubleFactorial * 2^n) * n.factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega, factorial_succ, factorial_succ, ih, factorial_succ n, pow_succ]
    cases n with
    | zero => decide
    | succ n =>
      rw [show 2*(n+1)+2-1 = (2*(n+1)-1)+2 by omega, doubleFactorial_add_two]
      have h : 2*(n+1)-1+2 = 2*(n+1)+1 := by omega
      rw [h]; ring

private lemma count (n : ℕ) : (n+1).factorial * catalan n = (2*n-1).doubleFactorial * 2^n := by
  apply Nat.eq_of_mul_eq_mul_right (factorial_pos n)
  have h := choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n=n by omega, fac] at h
  rw [factorial_succ]
  calc
    _ = ((n+1)*catalan n) * n.factorial * n.factorial := by ring
    _ = _ := by rw [succ_mul_catalan_eq_centralBinom]; exact h

private lemma prodCount (k m : ℕ) (hk : k > 0) : ((2*k).factorial * catalan (2*k-1)) * attachmentCount k m = (4*k+2*m-3).doubleFactorial * 2^(2*k+m-1) := by
  simp only [attachmentCount, if_neg (by omega : k ≠ 0)]
  induction m with
  | zero =>
    simp only [Finset.prod_range_zero, mul_one, mul_zero, add_zero]
    convert count (2*k-1) using 2 <;> congr 1 <;> omega
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show 4*k+2*(m+1)-3 = (4*k+2*m-3)+2 by omega, doubleFactorial_add_two, show 2*k+(m+1)-1 = (2*k+m-1)+1 by omega, pow_succ, show 4*k+2*m-3+2 = 4*k-1+2*m by omega]; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07911.main := by
  intro k m h
  cases k with
  | zero =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [show attachmentCount 0 (n+1) = (n+1).factorial * catalan n by simp [attachmentCount]]
    rw [show (4 * 0 + 2 * (n+1) - 3) = 2*n-1 by omega]
    rw [show (2 * 0 + (n+1) - 1) = n by omega]
    simpa using (count n : (n+1).factorial * catalan n = _) 
  | succ k =>
    rw [← prodCount _ _ (by omega)]
    symm
    apply Nat.mul_div_cancel_left
    apply Nat.mul_pos (factorial_pos _)
    have hc := succ_mul_catalan_eq_centralBinom (2*(k+1)-1)
    have hp := Nat.centralBinom_pos (2*(k+1)-1)
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hc
    omega
