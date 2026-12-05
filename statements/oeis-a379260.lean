import Mathlib

/-!
# A379260: Index of first appearance of n in sequence A379049.

Source: https://oeis.org/A379260
Credit: @bufoproover

Conjecture: a(n) is defined for all integer n > 1. Here a(n) is the least
nonnegative index k such that A379049(k) = n. ([oeis.org](https://oeis.org/A379260/internal))

Write k in balanced ternary, with digits 1, 0, and −1 (denoted T in OEIS).
The digit in position i, of weight 3^i, corresponds to the prime at index i
in the increasing list of primes, with 2 at index 0. A379049(k) is the sum
of the product of the primes at digits 1 and the product of the primes at
digits −1. Zero digits are ignored, and an empty product is 1, so
A379049(0) = 2. ([oeis.org](https://oeis.org/A379049))

In the definition below, the digit at position i is computed by adding
(3^i − 1)/2 to k, taking the integer quotient by 3^i, and reducing it
modulo 3, with residue 2 interpreted as −1. Positions beyond k have digit
zero and are omitted.
-/

namespace OMA.S_oeis_a379260

def balancedTernaryDigit (k i : ℕ) : ℤ :=
  let place : ℕ := 3 ^ i
  let r := ((k + (place - 1) / 2) / place) % 3
  if r = 2 then -1 else (r : ℤ)

noncomputable def a379049 (k : ℕ) : ℕ :=
  ((Finset.range (k + 1)).prod fun i =>
    if balancedTernaryDigit k i = 1 then Nat.nth Nat.Prime i else 1) +
  ((Finset.range (k + 1)).prod fun i =>
    if balancedTernaryDigit k i = -1 then Nat.nth Nat.Prime i else 1)

theorem main :
    ∀ n : ℤ, 1 < n → ∃ k : ℕ, IsLeast {j : ℕ | (a379049 j : ℤ) = n} k := by
  sorry

end OMA.S_oeis_a379260
