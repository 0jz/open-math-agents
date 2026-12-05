import Mathlib

/-!
# A295423: Middle-part sizes in the symmetric representation of sigma

Source: https://oeis.org/A295423
Credit: @bufoproover

For every positive even integer other than 2, 4, 6, 10, and 14, there is a
positive integer k whose symmetric representation of sigma(k) has an odd
number of parts and whose middle part has the given size. The qualifying
values of k are listed in increasing order in A295423, starting at index 1.
The conjecture requires an occurrence, not a least witness or a claim of
nonoccurrence for the five exceptions. ([oeis.org](https://oeis.org/A295423))

The diagram for k consists of the unit squares between paths k and k - 1.
Path k runs from (0, k) to (k, 0), starting east and alternating east and
south legs. If C(k, l) counts the ways to write a positive integer at most
k as a sum of l consecutive positive integers in increasing order, the
first leg lengths are C(k, l) - C(k, l + 1), for l from 1 through the
largest r with r(r + 1)/2 ≤ k. The remaining leg lengths are these in
reverse order. Path 0 is the single vertex at the origin. ([oeis.org](https://oeis.org/A237593))

At x - y = j - k, for j from 1 through 2k - 1, the width is the difference
of the x-coordinates of the two path vertices on that line. The ordered
parts are the maximal runs of positive widths, from the y-axis towards
the x-axis. A part has size equal to the sum of its widths, and parts
meeting only at a point stay separate. For an odd number of parts, the
middle part is the one at zero-based index length / 2 and contains the
diagonal. ([oeis.org](https://oeis.org/A249351))

The source separately notes that size 6 would require legs of length 3 at
the diagonal and is impossible if Conjecture (2) of A285356 holds. It gives
the same conditional exclusion for sizes 10 and 14 unless the middle part
touches the preceding part at a point. ([oeis.org](https://oeis.org/A295423))
-/

namespace OMA.S_oeis_a295423

def consecutiveStartCount (k l : ℕ) : ℕ :=
  (k - l * (l - 1) / 2) / l

def pathSteps (k : ℕ) : List DyckStep :=
  let r := (Nat.sqrt (8 * k + 1) - 1) / 2
  let first := (List.range r).flatMap fun i =>
    List.replicate
      (consecutiveStartCount k (i + 1) - consecutiveStartCount k (i + 2))
      (if i % 2 = 0 then DyckStep.U else DyckStep.D)
  first ++ first.reverse.map (fun
    | DyckStep.U => DyckStep.D
    | DyckStep.D => DyckStep.U)

def diagramWidths (k : ℕ) : List ℕ :=
  let outer := pathSteps k
  let inner := pathSteps (k - 1)
  let eastCount (steps : List DyckStep) (j : ℕ) :=
    ((steps.take j).filter (fun step => decide (step = DyckStep.U))).length
  (List.range (2 * k - 1)).map fun i =>
    eastCount outer (i + 1) - eastCount inner i

noncomputable def partSizes (k : ℕ) : List ℕ :=
  (((diagramWidths k).splitOn 0).filter (fun run => !run.isEmpty)).map List.sum

theorem main :
    ∀ m : ℕ, 0 < m → Even m → m ∉ ({2, 4, 6, 10, 14} : Finset ℕ) →
      ∃ k : ℕ,
        let parts := partSizes k
        0 < k ∧ Odd parts.length ∧ parts[parts.length / 2]? = some m := by
  sorry

end OMA.S_oeis_a295423
