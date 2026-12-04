import OMAReductions.R_oeis_a121111_R1
import Mathlib

-- Step oeis-a121111.R1.H1: for every n <= 300 the kernel iterates the digit product 11 times and
-- lands below 10 (the side conditions on the digits of n are not needed).

namespace OMAHelp_ck

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ck1 : ∀ n < 301, OMA.S_oeis_a121111.dp^[11] n < 10 := by decide +kernel

end OMAHelp_ck

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a121111_R1.H1 := by
  have key : ∀ n < 301, OMA.S_oeis_a121111.dp^[11] n < 10 := OMAHelp_ck.ck1
  intro n hn _ _
  exact key n (by omega)
