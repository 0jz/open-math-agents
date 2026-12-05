import Mathlib

/-!
# A087481: Number of polynomials of the form x^n +- x^(n-1) +- x^(n-2) +- ... +- 1 irreducible over the integers.

Source: https://oeis.org/A087481
Credit: @bufoproover

For each positive degree n, let a(n) count the irreducible polynomials among
the 2^n monic integer polynomials whose coefficient of x^i is independently
chosen to be 1 or -1 for each 0 ≤ i < n, including the constant coefficient.
Each distinct polynomial is counted once, and irreducibility is taken in ℤ[x].
The source enumerates the sign choices by the integers 0 ≤ b < 2^n, using
bit i of b, numbered from the least significant bit, to choose the coefficient
of x^i: a set bit gives 1 and an unset bit gives -1.

The stated formula is a(n) = 2^n for positive terms of A071642. The source
lists 1, 2, 4, 10, 12, and 18 as examples. Degree 1 is included separately;
for n > 1, membership in A071642 means that n + 1 is prime and 2 has
multiplicative order n modulo n + 1, as in A001122. No converse is asserted.
-/

namespace OMA.S_oeis_a087481

def IsSignPolynomial (n : ℕ) (p : Polynomial ℤ) : Prop :=
  p.Monic ∧ p.natDegree = n ∧
    (∀ i : ℕ, i < n → (p.coeff i = 1 ∨ p.coeff i = -1))

noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : Polynomial ℤ // IsSignPolynomial n p ∧ Irreducible p}

noncomputable def polynomialOfBits (n b : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ n + (Finset.range n).sum
    (fun i => Polynomial.monomial i (if b.testBit i then 1 else -1))

theorem main :
    ∀ n : ℕ, 0 < n →
      Nat.card {p : Polynomial ℤ // IsSignPolynomial n p} = 2 ^ n ∧
      a n = Nat.card {b : Fin (2 ^ n) // Irreducible (polynomialOfBits n b.val)} ∧
      ((n = 1 ∨ (1 < n ∧ Nat.Prime (n + 1) ∧ orderOf (2 : ZMod (n + 1)) = n)) →
        a n = 2 ^ n) := by
  sorry

end OMA.S_oeis_a087481
