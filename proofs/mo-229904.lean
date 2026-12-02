import OMAStatements.S_mo_229904
import Mathlib

open OMA.S_mo_229904

lemma mat_eq (a b c : ℂ) (h : a + c ≠ 0) :
    x₁ a * x₂ b * x₁ c = x₂ (b * c / (a + c)) * x₁ (a + c) * x₂ (a * b / (a + c)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [x₁, x₂, Matrix.mul_apply, Fin.sum_univ_three]
  ring_nf at *
  all_goals grind

theorem OMA.solution : type_of% @OMA.S_mo_229904.main := by
  constructor
  · intro h
    have he := h 1 2 5 (by norm_num : (1 : ℂ) + 5 ≠ 0)
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 1) he
    norm_num [x₁, x₂, Matrix.mul_apply, Fin.sum_univ_three] at hij
    field_simp at *
    simp_all
  · intro a b c h
    exact mat_eq a b c h
