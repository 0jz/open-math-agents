import OMAReductions.R_OeisA218585_conjecture_1_R2
import Mathlib

/-!
Step `OeisA218585.conjecture_1.R2.H1`.
A218585 counts the partitions `n = x + y` with `0 < x ≤ y` for which `x ^ 2 + x * y + y ^ 2` is
prime, and the conjecture is that this count is positive except at `n = 8`. On `2 ≤ n ≤ 100` the
count is a sum of at most 50 primality tests of numbers below `10 ^ 4`, so one `decide` over
`Finset.Icc 2 100` produces, for each `n`, either `n = 8` or `0 < a n`; the first alternative
contradicts the hypothesis `n ≠ 8` and the second is the goal.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_OeisA218585_conjecture_1_R2.H1 := by
  intro n h1 h2 h8
  have h : (∀ m ∈ Finset.Icc 2 100, m = 8 ∨ 0 < OeisA218585.a m) := by decide
  obtain (he | hpos) := h n ⟨h1, h2⟩
  · exact absurd he h8
  · exact hpos
