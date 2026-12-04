import OMAReductions.R_oeis_a128666_R1
import Mathlib

-- Step oeis-a128666.R1.H1: the generalized Wilson primes 5, 2, 7, 10429, 5, 11, 17 of orders 1 to 7,
-- with the divisibility checked by kernel computation.

open OMA.S_oeis_a128666 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a128666_R1.H1 := by
  intro n h1 h7
  interval_cases n
  · exact ⟨5, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨2, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨7, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨10429, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨5, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨11, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨17, by norm_num, by norm_num, by decide +kernel⟩
