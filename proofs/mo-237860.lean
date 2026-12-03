import OMAStatements.S_mo_237860
import Mathlib

open OMA.S_mo_237860

theorem OMA.solution : type_of% @OMA.S_mo_237860.main := by
  intro a ha
  constructor <;> ext i j <;> rw [Matrix.mul_apply, Fin.sum_univ_two] <;>
    fin_cases i <;> fin_cases j <;> simp [skew, Matrix.one_apply, ha]
