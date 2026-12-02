import Mathlib

/-!
# First values of the sum of binomials times Catalan numbers

The question asks for a bijection between `(4321)`-avoiding involutions in `S_n` and
`(n, n+1, n+2)`-core partitions, both counted by `∑_{k ≥ 0} C(n, 2k) C_k`, the Motzkin numbers.
Formalized here: the first values of that sum: for `n = 0, ..., 6` it equals
`1, 1, 2, 4, 9, 21, 51`.

Source: https://mathoverflow.net/questions/257011
-/

namespace OMA.S_mo_257011

theorem main : (List.range 7).map (fun n => ∑ k ∈ Finset.range (n + 1), Nat.choose n (2 * k) * catalan k) =
    [1, 1, 2, 4, 9, 21, 51] := by
  sorry

end OMA.S_mo_257011
