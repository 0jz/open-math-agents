import OMAStatements.S_mo_207466
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_207466.main := by
  refine ⟨Ioi 0, id, contDiff_id, rfl, ?_, ?_, ?_⟩
  · simp
  · let e : Ioi (0 : ℝ) ≃ₜ ℝ := Real.expOrderIso.toHomeomorph.symm
    exact ⟨e.trans Homeomorph.unitBall⟩
  · rintro ⟨f,K,hK,_,h⟩
    let x : Ioi (0 : ℝ) := ⟨2*K+2, by change 0 < 2*K+2; linarith⟩
    let y : Ioi (0 : ℝ) := ⟨1, by norm_num⟩
    have hx := (f x).property
    have hy := (f y).property
    have hb := dist_triangle ((f x).val) 0 ((f y).val)
    rw [dist_comm 0] at hb
    have hl := (h x y).1
    change |(2*K+2)-1| ≤ K * dist (f x).val (f y).val at hl
    rw [abs_of_nonneg (by linarith)] at hl
    change dist (f x).val 0 < 1 at hx
    change dist (f y).val 0 < 1 at hy
    nlinarith [mul_lt_mul_of_pos_left (show dist (f x).val (f y).val < 2 by linarith) hK]
