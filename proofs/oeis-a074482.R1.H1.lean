import OMAReductions.R_oeis_a074482_R1
import Mathlib

-- Step oeis-a074482.R1.H1: explicit hit indices for n = 0, ..., 15, evaluated by the kernel.

open OMA.S_oeis_a074482 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a074482_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨396, by norm_num, by decide +kernel⟩
  · exact ⟨395, by norm_num, by decide +kernel⟩
  · exact ⟨394, by norm_num, by decide +kernel⟩
  · exact ⟨3, by norm_num, by decide +kernel⟩
  · exact ⟨10, by norm_num, by decide +kernel⟩
  · exact ⟨9, by norm_num, by decide +kernel⟩
  · exact ⟨24, by norm_num, by decide +kernel⟩
  · exact ⟨23, by norm_num, by decide +kernel⟩
  · exact ⟨28, by norm_num, by decide +kernel⟩
  · exact ⟨13, by norm_num, by decide +kernel⟩
  · exact ⟨4, by norm_num, by decide +kernel⟩
  · exact ⟨25, by norm_num, by decide +kernel⟩
  · exact ⟨24, by norm_num, by decide +kernel⟩
  · exact ⟨9, by norm_num, by decide +kernel⟩
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · exact ⟨15, by norm_num, by decide +kernel⟩
