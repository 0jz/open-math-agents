import OMAReductions.R_Erdos10_erdos_10_R1_H2_R2
import Mathlib

/-!
Step `Erdos10.erdos_10.R1.H2.R2.H1`.
Every odd `n` with `3 ≤ n ≤ 1000` is a prime plus a sum of at most ten distinct powers of two:
take the prime `3` and expand `n - 3 ≤ 997 < 2 ^ 10` in binary. One `decide` over
`Finset.Icc 0 997` proves both that the binary digit set has at most ten elements and that the
corresponding powers of two sum back to `n - 3`, so the same construction serves all `998` values
of `n` at once and `N = 3` (the smallest possible threshold, since `n = 1` admits no such
representation) discharges the step.
-/

/-- The set of bit positions below `10` of `m`, as a `Finset`. -/
def bitsOf (m : ℕ) : Finset ℕ := (Finset.range 10).filter (fun e => Nat.testBit m e)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_Erdos10_erdos_10_R1_H2_R2.H1 := by
  refine ⟨3, ?_⟩
  intro n hn h1000 hodd
  have key : ∀ m ∈ Finset.Icc 0 997, (bitsOf m).card ≤ 10 ∧ ∑ e ∈ bitsOf m, 2 ^ e = m := by decide
  obtain ⟨hcard, hsum⟩ := key (n - 3) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  exact ⟨3, by decide, bitsOf (n - 3), hcard, by rw [hsum]; omega⟩
