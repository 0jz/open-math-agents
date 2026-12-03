import OMAStatements.S_mo_218665
import Mathlib

open Matrix

 theorem OMA.solution : type_of% @OMA.S_mo_218665.main := by
  intro a b ha hb
  have h02 : (OMA.S_mo_218665.L a b * OMA.S_mo_218665.L a b) 0 2 = a * b := by
    simp [OMA.S_mo_218665.L, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨h02, ?_, ?_⟩
  · rw [h02]
    positivity
  · intro i
    fin_cases i <;>
      simp [OMA.S_mo_218665.L, Matrix.mul_apply, Fin.sum_univ_three]
