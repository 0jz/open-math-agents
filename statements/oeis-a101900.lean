import Mathlib

/-!
# A101900: Column 0 of the lower triangular matrix A101897

Source: https://oeis.org/A101900
Credit: @bufoproover

For every nonnegative integer `n`, the conjecture is that `|a(n)|` is the
number of permutations of length `n` avoiding the dotted pattern `23\dot{1}`.
The empty permutation is included at `n = 0`.

The signed term `a(n)` is `T(n, 0)`, where `T` is A101897. Rows and columns
start at zero, and entries above the diagonal are zero. Column `k`, read
from row `k` onward, is column zero of `T^(k+1)` read from row zero: for
`0 ≤ k ≤ n`, `T(n, k)` is the entry at `(n - k, 0)` of that matrix power.
The top entry is `T(0, 0) = 1`, and every row of positive index sums to zero.
For `k > 0`, the power entry used in row `n` is computed in the leading
`n × n` truncation.

In the dotted-pattern convention of Baril, a permutation avoids `23\dot{1}`
if every inversion extends to an occurrence of `231`: the two entries of
the inversion can be either the first and third or the second and third
entries of the occurrence. The positions need not be consecutive. Positions
and values are both represented by `Fin n` in their usual order, and each
qualifying permutation is counted once.
-/

namespace OMA.S_oeis_a101900

open scoped BigOperators

def nextRowTail {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) : ℤ :=
  (M ^ (k.val + 2))
    ⟨n - (k.val + 1), by have hk := k.isLt; omega⟩
    ⟨0, by have hk := k.isLt; omega⟩

def triangle : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ
  | 0 => 0
  | n + 1 =>
      let M := triangle n
      let tail := nextRowTail M
      let first : ℤ := if n = 0 then 1 else -(∑ k : Fin n, tail k)
      Matrix.of fun i j =>
        if hi : i.val < n then
          if hj : j.val < n then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else
          Matrix.vecCons first tail j

def a (n : ℕ) : ℤ :=
  triangle (n + 1) (Fin.last n) 0

def AvoidsDotted231 {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j → p j < p i →
    ∃ k : Fin n,
      (i < k ∧ k < j ∧ p i < p k) ∨
      (k < i ∧ p j < p k ∧ p k < p i)

noncomputable def avoidingCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter AvoidsDotted231).card

theorem main : ∀ n : ℕ, (a n).natAbs = avoidingCount n := by
  sorry

end OMA.S_oeis_a101900
