import OMAStatements.S_mo_489410
import Mathlib

namespace OMA.P_mo_489410

theorem e1 : (Matrix.single 0 1 (1 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single 1 0 1 =
    Matrix.single 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

theorem e2 : (Matrix.single 1 0 (1 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single 0 1 1 =
    Matrix.single 1 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

theorem e3 : (Matrix.single 0 0 (1 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single 1 1 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

theorem d00 : (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.single 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]

theorem d11 : (Matrix.diagonal ![0, 1] : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.single 1 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]

end OMA.P_mo_489410

open OMA.P_mo_489410 in
theorem OMA.solution : type_of% @OMA.S_mo_489410.main := by
  refine ⟨fun ψ h => ?_, fun π h => ?_⟩
  · have a0 := h 1 0
    have a1 := h 0 1
    rw [d00] at a0
    rw [d11] at a1
    have m1 := congrArg ψ e1
    have m2 := congrArg ψ e2
    rw [map_mul, a0] at m1
    rw [map_mul, a1] at m2
    rw [mul_comm] at m2
    rw [m2] at m1
    exact zero_ne_one m1
  · have a0 := h 1
    have m1 := congrArg π e1
    have m2 := congrArg π e2
    have m3 := congrArg π e3
    rw [map_mul, a0] at m1
    rw [map_mul] at m2
    rw [map_mul, map_zero, a0, one_mul] at m3
    rw [mul_comm, m1] at m2
    rw [← m2] at m3
    exact one_ne_zero m3
