import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Determinant Evaluation

Source: https://mathoverflow.net/questions/209580

For every size, positive integer c, and tuple of positive integers a,
the determinant in the question has an explicit evaluation by products and
integer quotients. Fin indices are zero-based, so the difference j - i is
unchanged from the source. A binomial coefficient is zero when its lower
index is negative or exceeds its upper index.

The product uses the Vandermonde factors at the points B^(R^i), with R
chosen to give each row a separate exponent digit. The two rounded quotients
extract the signed coefficient at exponent E. All parameters in the formula
are explicit in the inputs.
-/

namespace OMA.S_mo_209580

open scoped BigOperators

def binomialWithIntIndex (n : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then (n.choose k.toNat : ℤ) else 0

/-- Round the quotient to the nearest integer, with ties rounded upward. -/
def roundedQuotient (numerator denominator : ℤ) : ℤ :=
  (2 * numerator + denominator) / (2 * denominator)

theorem main : ∀ (t c : ℕ) (a : Fin t → ℕ),
    0 < c → (∀ i, 0 < a i) →
    let total := ∑ i, (a i + c)
    let R := t + c + total + 1
    let B : ℤ := 2 * ((t.factorial : ℤ) * 2 ^ total + 1)
    let E := ∑ i : Fin t, (c + i.val) * R ^ i.val
    let P := (∏ i : Fin t, (1 + B ^ (R ^ i.val)) ^ (a i + c)) *
      ∏ i : Fin t, ∏ j ∈ Finset.Ioi i, (B ^ (R ^ j.val) - B ^ (R ^ i.val))
    (Matrix.of fun i j : Fin t =>
      binomialWithIntIndex (a i + c) ((a i : ℤ) - i.val + j.val)).det =
      roundedQuotient P (B ^ E) - B * roundedQuotient P (B ^ (E + 1)) := by
  sorry

end OMA.S_mo_209580
