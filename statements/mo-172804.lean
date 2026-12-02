import Mathlib

/-!
# Prime Hadamard matrices

Source: https://mathoverflow.net/questions/172804
Credit: @bufoproover

For every sufficiently large positive integer n, is there a Hadamard matrix H
of order 4n whose last row and last column are all ones, such that every other
row and every other column represents a prime number in base 2?

A Hadamard matrix of order m has integer entries in {−1, 1} and satisfies
H Hᵀ = m I. Rows and columns are indexed by `Fin m`: index i represents
position i.val + 1 in the source, so the last index is the one with
i.val + 1 = m. To read a row or column, encode −1 as 0 and 1 as 1.
Read rows from left to right and columns from top to bottom, with the most
significant digit first and with leading zeros allowed. The final digit is
included in each reading, but the last row and the last column themselves
are not tested for primality.

The source also conjectures that `(4n ln 2)^(8n − 2) * ph(n) / h(n)` tends
to 1 as n tends to infinity. Here h(n) counts all labeled Hadamard matrices
of order 4n with the specified last row and column, and ph(n) counts those
that also satisfy the primality condition. The quotient is taken in the
reals, with value zero if h(n) = 0. This convention does not affect the
limit when the eventual existence assertion holds. The value at n = 0
does not affect either assertion.
-/

namespace OMA.S_mo_172804

abbrev ZMatrix (m : ℕ) := Matrix (Fin m) (Fin m) ℤ

def IsNormalizedHadamard {m : ℕ} (H : ZMatrix m) : Prop :=
  (∀ i j, H i j = -1 ∨ H i j = 1) ∧
  H * H.transpose = m • (1 : ZMatrix m) ∧
  (∀ i : Fin m, i.val + 1 = m → ∀ k : Fin m, H k i = 1 ∧ H i k = 1)

def binaryValue {m : ℕ} (a : Fin m → ℤ) : ℕ :=
  Nat.ofDigits 2 ((List.ofFn (fun i : Fin m => if a i = 1 then 1 else 0)).reverse)

def IsPrimeHadamard {m : ℕ} (H : ZMatrix m) : Prop :=
  IsNormalizedHadamard H ∧
  ∀ i : Fin m, i.val + 1 ≠ m →
    Nat.Prime (binaryValue (fun j => H i j)) ∧
    Nat.Prime (binaryValue (fun j => H j i))

noncomputable def h (n : ℕ) : ℕ :=
  Set.ncard {H : ZMatrix (4 * n) | IsNormalizedHadamard H}

noncomputable def ph (n : ℕ) : ℕ :=
  Set.ncard {H : ZMatrix (4 * n) | IsPrimeHadamard H}

theorem main :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ H : ZMatrix (4 * n), IsPrimeHadamard H) ∧
    Filter.Tendsto
      (fun n : ℕ =>
        (4 * (n : ℝ) * Real.log 2) ^ (8 * n - 2 : ℕ) *
          ((ph n : ℝ) / (h n : ℝ)))
      Filter.atTop (nhds (1 : ℝ)) := by
  sorry

end OMA.S_mo_172804
