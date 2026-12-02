import OMAStatements.S_mo_442523
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442523.main := by
  intro a b N L ε ha hb hε
  refine ⟨Polynomial.C a + Polynomial.C b * Polynomial.X, ?_, ?_, ?_⟩
  · intro x; simpa using hε
  · intro j hj
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      if_neg (by omega), if_neg (by omega)]
    simp
  · simp [Finset.sum_range_succ, Polynomial.coeff_C, Polynomial.coeff_X]
    linarith

