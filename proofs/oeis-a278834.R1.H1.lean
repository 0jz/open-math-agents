import OMAReductions.R_oeis_a278834_R1
import Mathlib

-- Step oeis-a278834.R1.H1: digit sums of F(0), ..., F(25) computed by the kernel.

open OMA.S_oeis_a278834 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a278834_R1.H1 := by
  have h : ∀ n < 26, v n ≤ 92 := by
    unfold v
    decide +kernel
  intro n hn
  exact h n (by omega)
