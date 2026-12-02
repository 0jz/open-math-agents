import OMAStatements.S_mo_376639

namespace OMA.Sol376639
open Polynomial OMA.S_mo_376639

theorem d0 : (Matrix.scalar (Fin 6) (0 : ℤ) - cartanE6).det = 3 := by decide +kernel

theorem d1 : (Matrix.scalar (Fin 6) (1 : ℤ) - cartanE6).det = 0 := by decide +kernel

theorem d2 : (Matrix.scalar (Fin 6) (2 : ℤ) - cartanE6).det = -1 := by decide +kernel

theorem d3 : (Matrix.scalar (Fin 6) (3 : ℤ) - cartanE6).det = 0 := by decide +kernel

theorem d4 : (Matrix.scalar (Fin 6) (4 : ℤ) - cartanE6).det = 3 := by decide +kernel

theorem d5 : (Matrix.scalar (Fin 6) (5 : ℤ) - cartanE6).det = 368 := by decide +kernel

theorem d6 : (Matrix.scalar (Fin 6) (6 : ℤ) - cartanE6).det = 2895 := by decide +kernel

theorem p1 : cartanE6.charpoly =
    (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1 : ℤ[X]) := by
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (s := ({0, 1, 2, 3, 4, 5, 6} : Finset ℤ))
  · have hcard : (({0, 1, 2, 3, 4, 5, 6} : Finset ℤ).card) = 7 := by decide +kernel
    have hf : cartanE6.charpoly.degree = 6 := by rw [Matrix.charpoly_degree_eq_dim]; simp
    have hg : ((X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) : ℤ[X]).degree ≤ 6 := by
      compute_degree!
    generalize cartanE6.charpoly = f at hf ⊢
    rw [hcard]
    exact lt_of_le_of_lt ((degree_sub_le _ _).trans (max_le hf.le hg)) (by norm_num)
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Matrix.eval_charpoly]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [d0]; norm_num
    · rw [d1]; norm_num
    · rw [d2]; norm_num
    · rw [d3]; norm_num
    · rw [d4]; norm_num
    · rw [d5]; norm_num
    · rw [d6]; norm_num

theorem quad (a : ℝ) : (X - C (2 - a)) * (X - C (2 + a)) = X ^ 2 - 4 * X + C (4 - a ^ 2) := by
  simp only [map_sub, map_add, map_pow, map_ofNat]
  ring

end OMA.Sol376639

open Polynomial OMA.S_mo_376639 OMA.Sol376639 in
theorem OMA.solution : type_of% @OMA.S_mo_376639.main := by
  refine ⟨p1, ?_⟩
  rw [Matrix.charpoly_map, p1]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : √3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ha : √(2 + √3) ^ 2 = 2 + √3 := Real.sq_sqrt (by positivity)
  have hb : √(2 - √3) ^ 2 = 2 - √3 := Real.sq_sqrt (by linarith)
  have e1 := quad (√(2 + √3))
  have e2 := quad (√(2 - √3))
  rw [ha] at e1
  rw [hb] at e2
  have lhs : ((X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1 : ℤ[X])).map
      (Int.castRingHom ℝ) = (X - C 1) * (X - C 3) *
        ((X ^ 2 - 4 * X + C (4 - (2 + √3))) * (X ^ 2 - 4 * X + C (4 - (2 - √3)))) := by
    have k1 : C (4 - (2 + √3)) * C (4 - (2 - √3)) = (1 : ℝ[X]) := by
      rw [← C_mul, show (4 - (2 + √3)) * (4 - (2 - √3)) = 4 - √3 ^ 2 by ring, h3]; norm_num
    have k2 : C (4 - (2 + √3)) + C (4 - (2 - √3)) = (4 : ℝ[X]) := by
      rw [← C_add, show 4 - (2 + √3) + (4 - (2 - √3)) = (4 : ℝ) by ring]; exact map_ofNat C 4
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat, map_one]
    rw [show (C (3 : ℝ)) = 3 from map_ofNat C 3]
    linear_combination (-(X - 1) * (X - 3) * (X ^ 2 - 4 * X)) * k2 + (-(X - 1) * (X - 3)) * k1
  rw [lhs, ← e1, ← e2]
  ring
