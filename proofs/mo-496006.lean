import OMAStatements.S_mo_496006
import Mathlib

open OMA.S_mo_496006 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496006.main) := by
  intro h
  have h1 := (h 3 (by norm_num) ⟨1, rfl⟩).1 1
  have hj : jacobiSym (1:ℤ) 3 = 1 := jacobiSym.one_left 3
  rw [hj] at h1
  have hcos : Real.cos (2 * Real.pi / 3) = -1/2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := by positivity
  have hc : (cosineMatrix 3 ((1:ℤ):ℝ)).det = -5/3 := by
    rw [show (cosineMatrix 3 ((1:ℤ):ℝ)).det
        = Matrix.det (n := Fin 2) (cosineMatrix 3 ((1:ℤ):ℝ)) from rfl, Matrix.det_fin_two]
    simp only [cosineMatrix]
    norm_num
    rw [hcos]
    field_simp
    nlinarith
  have hs : (sineMatrix 3 ((1:ℤ):ℝ)).det = -1 := by
    rw [show (sineMatrix 3 ((1:ℤ):ℝ)).det
        = Matrix.det (n := Fin 1) (sineMatrix 3 ((1:ℤ):ℝ)) from rfl, Matrix.det_fin_one]
    simp only [sineMatrix]
    norm_num
    rw [hsin]
    field_simp
  unfold g at h1
  rw [hc, hs] at h1
  norm_num at h1
