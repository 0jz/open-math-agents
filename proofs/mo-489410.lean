import OMAStatements.S_mo_489410
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_489410.main := by
  have e1 : (Matrix.diagonal ![(1:ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ) = !![0,1;0,0] * !![0,0;1,0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
  have e2 : (Matrix.diagonal ![(0:ℂ), 1] : Matrix (Fin 2) (Fin 2) ℂ) = !![0,0;1,0] * !![0,1;0,0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
  have e3 : (Matrix.single 0 0 (1:ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![0,1;0,0] * !![0,0;1,0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single]
  have e4 : (!![0,0;1,0] * !![0,1;0,0] : Matrix (Fin 2) (Fin 2) ℂ) * (!![0,1;0,0] * !![0,0;1,0]) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · intro ψ h
    have h1 := h 1 0
    have h2 := h 0 1
    rw [e1, map_mul] at h1
    rw [e2, map_mul, mul_comm] at h2
    rw [h1] at h2
    exact one_ne_zero h2
  · intro π h
    have h1 := h 1
    rw [e3, map_mul] at h1
    have h4 := congrArg π e4
    rw [map_mul, map_mul, map_mul, map_zero, mul_comm (π _) (π _), h1] at h4
    simp at h4
