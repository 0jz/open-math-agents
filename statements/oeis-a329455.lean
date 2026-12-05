import Mathlib

/-!
# A329455: Lexicographically earliest sequence with three prime sums in each five-term window

Source: https://oeis.org/A329455
Credit: @bufoproover

Does the lexicographically earliest infinite sequence of distinct nonnegative
integers with the following property exist? For every starting index `n ≥ 0`,
exactly three of the ten pairs of offsets `0 ≤ i < j ≤ 4` give a prime sum
`a(n+i) + a(n+j)`. The sequence is indexed from zero. If two different pairs
give the same prime sum, each pair counts separately.

Lexicographic comparison is among infinite sequences satisfying these
conditions: at the first index where two sequences differ, the one with the
smaller entry comes first. The sequence need not be obtainable by greedy
choices, and it is not required to contain every nonnegative integer.
-/

namespace OMA.S_oeis_a329455

def Admissible (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ ∀ n : ℕ,
    ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
      (fun p => p.1 < p.2 ∧ Nat.Prime (a (n + p.1.val) + a (n + p.2.val)))).card = 3

theorem main :
    ∃ a : ℕ → ℕ, Admissible a ∧
      ∀ b : ℕ → ℕ, Admissible b →
        a = b ∨ Pi.Lex (β := fun _ : ℕ => ℕ) Nat.lt (fun {_i} x y => x < y) a b := by
  sorry

end OMA.S_oeis_a329455
