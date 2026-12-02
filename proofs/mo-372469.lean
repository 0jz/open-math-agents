import OMAStatements.S_mo_372469
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_372469.main := by
  intro E _ _ v hv
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have h1 : (inner ℝ v v : ℝ) = ‖v‖ * ‖v‖ := by
    rw [real_inner_self_eq_norm_sq]; ring
  refine ⟨?_, ?_⟩
  · rw [h1, div_self (mul_ne_zero hn hn)]; exact Real.arccos_one
  · rw [inner_neg_right, norm_neg, h1, neg_div, div_self (mul_ne_zero hn hn)]
    exact Real.arccos_neg_one
