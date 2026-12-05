import Mathlib

/-!
# Can lattice join be an element of residuated pair?

Source: https://mathoverflow.net/questions/51819
Credit: @bufoproover

Can an ordinary nonempty lattice, with its usual lattice order and no
residuation operation specified in advance, admit a binary operation `/`
such that `(x ⊔ y) < z ↔ x < (y / z)` for all `x`, `y`, and `z`?
The finite model search reported in the edit suggests a negative answer:
no lattice admits such an operation for join.

The edit also reports finding an adjoint for meet and asks whether such
an adjoint exists in every lattice. The affirmative statement for this
part is that every ordinary nonempty lattice admits a binary operation
`/` such that `(x ⊓ y) < z ↔ x < (y / z)` for all `x`, `y`, and `z`.

In each part, both comparisons are strict. A solution on a given lattice
is one total operation `r : L → L → L`, with `r y z` denoting `y / z`,
that works for all triples in that lattice. There is no finiteness
restriction, and the meet operation sought need not use the same `/`
as the join operation sought.
-/

namespace OMA.S_mo_51819

theorem main :
    (¬ (∃ (L : Type*) (hL : Lattice L),
      letI : Lattice L := hL
      Nonempty L ∧
        (∃ r : L → L → L, ∀ x y z : L, (x ⊔ y) < z ↔ x < r y z))) ∧
    (∀ (L : Type*) [Lattice L], Nonempty L →
      ∃ r : L → L → L, ∀ x y z : L, (x ⊓ y) < z ↔ x < r y z) := by
  sorry

end OMA.S_mo_51819
