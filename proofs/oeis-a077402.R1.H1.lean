import OMAReductions.R_oeis_a077402_R1
import Mathlib

-- Step oeis-a077402.R1.H1: the first 51 iterates are computed by the kernel and none is a base-3 palindrome.

open OMA.S_oeis_a077402 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a077402_R1.H1 := by
  have h : ∀ k < 51, ¬ isPalBase3 (Nat.iterate revAdd3 k 103) := by
    unfold isPalBase3
    decide +kernel
  intro k hk
  exact h k (by omega)
