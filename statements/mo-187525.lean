import Mathlib

/-!
# combinatorial rectangles

Source: https://mathoverflow.net/questions/187525
Credit: @bufoproover

For positive integers `m` and `T`, let `S` be the set of all `m × m`
0–1 matrices that admit a partition into exactly `T` monochromatic
combinatorial rectangles. A combinatorial rectangle is the Cartesian
product of a row subset and a column subset. Each piece of a partition
must be nonempty and have all entries equal to 0 or all entries equal to 1.
Every entry must lie in exactly one piece. The number `T` is the size of
a partition, not necessarily the minimum possible size.

For each `T`, do there exist positive real constants `c_T` and `d_T`,
depending only on `T`, such that for every positive `m` there is a square
0–1 matrix `A` of side length `2 ^ ((log₂ m) ^ c_T)` in which every
matrix in `S` occurs as a combinatorial rectangle, and such that `A`
admits a partition into exactly `T ^ d_T` monochromatic combinatorial
rectangles?

Rows and columns are indexed from zero in their natural order. An
occurrence selects rows and columns in increasing order, not necessarily
consecutively, and must reproduce the given matrix entry for entry.
Occurrences of different matrices may overlap. The side length and
partition count are taken literally, without rounding: the corresponding
natural numbers must equal the displayed real powers.
-/

namespace OMA.S_mo_187525

def HasMonochromaticPartition {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (k : ℕ) : Prop :=
  ∃ R C : Fin k → Set (Fin n),
    (∀ t : Fin k, (R t).Nonempty ∧ (C t).Nonempty ∧
      ∃ b : Bool, ∀ i ∈ R t, ∀ j ∈ C t, A i j = b) ∧
    (∀ p : Fin n × Fin n, ∃! t : Fin k, p ∈ (R t).prod (C t))

theorem main :
    ∀ T : ℕ, 0 < T →
      ∃ (c d : ℝ) (k : ℕ),
        0 < c ∧ 0 < d ∧ (k : ℝ) = Real.rpow (T : ℝ) d ∧
        ∀ m : ℕ, 0 < m →
          ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) Bool),
            (n : ℝ) = Real.rpow 2 (Real.rpow (Real.logb 2 (m : ℝ)) c) ∧
            HasMonochromaticPartition A k ∧
            (∀ B : Matrix (Fin m) (Fin m) Bool, HasMonochromaticPartition B T →
              ∃ r s : Fin m ↪o Fin n,
                A.submatrix (fun i : Fin m => r i) (fun j : Fin m => s j) = B) := by
  sorry

end OMA.S_mo_187525
