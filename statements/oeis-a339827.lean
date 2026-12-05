import Mathlib

/-!
# A339827: a(n) = least k such that the first n-block in A339824 occurs in A339825 beginning at the k-th term.

Source: https://oeis.org/A339827
Credit: @bufoproover

A339824 and A339825 are the even and odd bisections, respectively, of the
Fibonacci word A003849, with both bisections indexed from zero. The odd
bisection uses a plus sign before the second floor, as in the Mathematica
code for A339825. ([oeis.org](https://oeis.org/A339824/internal))

The conjecture refers to the sequence that begins with one 3, two 4s,
six 8s, and six 12s. These values use the reverse of the prefix search
in the title: for each positive length n, a(n) is the least one-based
position in A339824 at which the length-n prefix of A339825 occurs.
A block consists of consecutive terms, and a match requires equality
at every offset from zero through n − 1.

The conjecture is that a(n) takes infinitely many distinct values, in
which case every finite block in A339824 occurs infinitely many times
in A339825. This recurrence retains the direction stated in the
conjecture and ranges over every starting index and every positive
block length, counting distinct starting indices of occurrences.
-/

namespace OMA.S_oeis_a339827

noncomputable def a339824 (n : ℕ) : ℤ :=
  2 - Int.floor ((2 * (n : ℝ) + 2) * Real.goldenRatio) +
    Int.floor ((2 * (n : ℝ) + 1) * Real.goldenRatio)

noncomputable def a339825 (n : ℕ) : ℤ :=
  2 - Int.floor ((2 * (n : ℝ) + 3) * Real.goldenRatio) +
    Int.floor ((2 * (n : ℝ) + 2) * Real.goldenRatio)

def blockMatches (evenStart oddStart length : ℕ) : Prop :=
  ∀ j : ℕ, j < length → a339824 (evenStart + j) = a339825 (oddStart + j)

noncomputable def a339827
    (h : ∀ n : ℕ+, ∃ k : ℕ, blockMatches k 0 (n : ℕ)) (n : ℕ+) : ℕ := by
  classical
  exact Nat.find (p := fun k => blockMatches k 0 (n : ℕ)) (h n) + 1

theorem main :
    ∃ h : ∀ n : ℕ+, ∃ k : ℕ, blockMatches k 0 (n : ℕ),
      (Set.range (a339827 h)).Infinite ∧
        ((Set.range (a339827 h)).Infinite →
          ∀ (i : ℕ) (n : ℕ+), {k : ℕ | blockMatches i k (n : ℕ)}.Infinite) := by
  sorry

end OMA.S_oeis_a339827
