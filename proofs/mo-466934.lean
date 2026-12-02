import OMAStatements.S_mo_466934
import Mathlib

open OMA.S_mo_466934

theorem OMA.solution : type_of% @OMA.S_mo_466934.main := by
  intro s r
  have hr := Real.sin_sq_add_cos_sq r
  have hs := Real.sin_sq_add_cos_sq s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination Real.cos r ^ 2 * hs + hr
  · linear_combination Real.cos r ^ 2 * hs
  · linear_combination Real.sin r ^ 2 * hs + hr
  · ring
  · simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos s).const_mul (Real.cos r)
  · exact (Real.hasDerivAt_sin s).const_mul (Real.cos r)
  · simpa [neg_mul] using (Real.hasDerivAt_cos r).mul_const (Real.cos s)
  · simpa [neg_mul] using (Real.hasDerivAt_cos r).mul_const (Real.sin s)
  · exact Real.hasDerivAt_sin r
