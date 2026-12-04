import OMAReductions.R_oeis_a120299_R1
import Mathlib

/-!
Step `oeis-a120299.R1.H1`.

A120299 on `2 ≤ n ≤ 20`: the greatest prime factor of `b n = n! * H_n` (built by the recurrence
`b (n+1) = (n+1) * b n + n!`) equals that of `c n`, the numerator of `n * H_n`. Every value
involved factors over primes below `1.2 * 10 ^ 7`, so `Nat.primeFactors` and the `Finset.sup`
are evaluated literally and each equality is discharged by `decide`.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a120299_R1.H1 := by
  intro n h2 h20
  interval_cases n
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
