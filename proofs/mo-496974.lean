import OMAStatements.S_mo_496974
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_496974.main := by
  intro A h hA
  have hd : A.det = 1 := h.2
  rw [Matrix.det_fin_two] at hd
  have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hA
  have f := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hA
  have g := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hA
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e f g
  have ht : A 0 0 + A 1 1 ≠ 0 := by
    intro hz
    have bad : (2 : ℂ) = 0 := by linear_combination A 0 0 * hz - e - hd
    norm_num at bad 
  have hb : A 0 1 = 0 := (mul_eq_zero.mp (show A 0 1 * (A 0 0 + A 1 1) = 0 by linear_combination f)).resolve_right ht
  have hc : A 1 0 = 0 := (mul_eq_zero.mp (show A 1 0 * (A 0 0 + A 1 1) = 0 by linear_combination g)).resolve_right ht
  rw [hb, zero_mul, add_zero] at e
  rw [hb, zero_mul, sub_zero] at hd
  have ha : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by linear_combination e
  rcases mul_eq_zero.mp ha with hp | hn
  · have hp' : A 0 0 = 1 := sub_eq_zero.mp hp
    simp [hp'] at hd
    left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hp', hd, hb, hc, Matrix.one_apply]
  · have hn' : A 0 0 = -1 := by linear_combination hn
    have hd' : A 1 1 = -1 := by rw [hn'] at hd; linear_combination -hd
    right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hn', hd', hb, hc, Matrix.one_apply]
