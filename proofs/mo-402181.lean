import OMAStatements.S_mo_402181
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402181.main := by
  intro y t w hw
  refine ⟨?_, ?_⟩
  · have h1 := (hw.fun_pow 2).sub_const y
    have h2 := h1.fun_pow 2
    refine h2.congr_deriv ?_
    norm_num
    ring
  · have : 0 ≤ (w t) ^ 2 * ((w t) ^ 2 - y) ^ 2 := by positivity
    nlinarith

