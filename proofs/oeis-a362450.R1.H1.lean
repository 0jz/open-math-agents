import OMAReductions.R_oeis_a362450_R1
import Mathlib

-- Step oeis-a362450.R1.H1: the bounded range n <= 8, checked by kernel computation.

open OMA.S_oeis_a362450 in
theorem OMA.solution : OMA.R_oeis_a362450_R1.H1 := by
  unfold OMA.R_oeis_a362450_R1.H1
  decide +kernel
