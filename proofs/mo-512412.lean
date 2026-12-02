import OMAStatements.S_mo_512412
import Mathlib

namespace W298

noncomputable def F0 : Fin 4 → OMA.S_mo_512412.Mat 6 := ![
 !![0,0,0,0,0,0; 0,0,0,0,0,0; 0,0,0,0,0,0; 0,0,0,0,0,0; 0,0,0,0,0,2; 0,0,0,0,-2,0],
 !![0,0,0,0,0,0; 0,0,1,0,0,0; 0,-1,0,0,0,0; 0,0,0,0,0,1; 0,0,0,0,0,0; 0,0,0,-1,0,0],
 !![0,0,0,1,2,2; 0,0,0,0,0,0; 0,0,0,1,-1,0; -1,0,-1,0,0,0; -2,0,1,0,0,0; -2,0,0,0,0,0],
 !![0,0,0,-1,0,-1; 0,0,0,1,1,0; 0,0,0,2,0,2; 1,-1,-2,0,0,0; 0,-1,0,0,0,0; 1,0,-2,0,0,0]]

noncomputable def A0 : OMA.S_mo_512412.Mat 6 := Matrix.diagonal ![1, 1, 1, -1, -1, -1]

noncomputable def B0 : OMA.S_mo_512412.Mat 4 := Matrix.diagonal ![1, 1, -1, -1]

theorem inf (A : OMA.S_mo_512412.Mat 6) (B : OMA.S_mo_512412.Mat 4)
    (hAB : ∀ i, A.transpose * F0 i + F0 i * A = OMA.S_mo_512412.mix B F0 i) :
    ∃ a b : ℂ, A = a • (1 : OMA.S_mo_512412.Mat 6) ∧ B = b • (1 : OMA.S_mo_512412.Mat 4) := by
  have e003 := congrFun (congrFun (hAB 0) 0) 3
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e003
  have e004 := congrFun (congrFun (hAB 0) 0) 4
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e004
  have e005 := congrFun (congrFun (hAB 0) 0) 5
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e005
  have e012 := congrFun (congrFun (hAB 0) 1) 2
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e012
  have e013 := congrFun (congrFun (hAB 0) 1) 3
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e013
  have e014 := congrFun (congrFun (hAB 0) 1) 4
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e014
  have e015 := congrFun (congrFun (hAB 0) 1) 5
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e015
  have e024 := congrFun (congrFun (hAB 0) 2) 4
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e024
  have e025 := congrFun (congrFun (hAB 0) 2) 5
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e025
  have e034 := congrFun (congrFun (hAB 0) 3) 4
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e034
  have e035 := congrFun (congrFun (hAB 0) 3) 5
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e035
  have e045 := congrFun (congrFun (hAB 0) 4) 5
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e045
  have e101 := congrFun (congrFun (hAB 1) 0) 1
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e101
  have e102 := congrFun (congrFun (hAB 1) 0) 2
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e102
  have e103 := congrFun (congrFun (hAB 1) 0) 3
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e103
  have e104 := congrFun (congrFun (hAB 1) 0) 4
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e104
  have e105 := congrFun (congrFun (hAB 1) 0) 5
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e105
  have e112 := congrFun (congrFun (hAB 1) 1) 2
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e112
  have e113 := congrFun (congrFun (hAB 1) 1) 3
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e113
  have e114 := congrFun (congrFun (hAB 1) 1) 4
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e114
  have e115 := congrFun (congrFun (hAB 1) 1) 5
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e115
  have e123 := congrFun (congrFun (hAB 1) 2) 3
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e123
  have e124 := congrFun (congrFun (hAB 1) 2) 4
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e124
  have e125 := congrFun (congrFun (hAB 1) 2) 5
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e125
  have e134 := congrFun (congrFun (hAB 1) 3) 4
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e134
  have e135 := congrFun (congrFun (hAB 1) 3) 5
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e135
  have e145 := congrFun (congrFun (hAB 1) 4) 5
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e145
  have e201 := congrFun (congrFun (hAB 2) 0) 1
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e201
  have e202 := congrFun (congrFun (hAB 2) 0) 2
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e202
  have e203 := congrFun (congrFun (hAB 2) 0) 3
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e203
  have e204 := congrFun (congrFun (hAB 2) 0) 4
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e204
  have e205 := congrFun (congrFun (hAB 2) 0) 5
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e205
  have e212 := congrFun (congrFun (hAB 2) 1) 2
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e212
  have e213 := congrFun (congrFun (hAB 2) 1) 3
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e213
  have e214 := congrFun (congrFun (hAB 2) 1) 4
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e214
  have e215 := congrFun (congrFun (hAB 2) 1) 5
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e215
  have e223 := congrFun (congrFun (hAB 2) 2) 3
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e223
  have e224 := congrFun (congrFun (hAB 2) 2) 4
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e224
  have e225 := congrFun (congrFun (hAB 2) 2) 5
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e225
  have e234 := congrFun (congrFun (hAB 2) 3) 4
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e234
  have e235 := congrFun (congrFun (hAB 2) 3) 5
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e235
  have e245 := congrFun (congrFun (hAB 2) 4) 5
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e245
  have e303 := congrFun (congrFun (hAB 3) 0) 3
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e303
  have e304 := congrFun (congrFun (hAB 3) 0) 4
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e304
  have e305 := congrFun (congrFun (hAB 3) 0) 5
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e305
  have e312 := congrFun (congrFun (hAB 3) 1) 2
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e312
  have e313 := congrFun (congrFun (hAB 3) 1) 3
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e313
  have e314 := congrFun (congrFun (hAB 3) 1) 4
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e314
  have e323 := congrFun (congrFun (hAB 3) 2) 3
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e323
  have e334 := congrFun (congrFun (hAB 3) 3) 4
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e334
  have e345 := congrFun (congrFun (hAB 3) 4) 5
  simp only [W298.F0, OMA.S_mo_512412.mix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul] at e345
  have a01 : A 0 1 = 0 := by linear_combination (1/2) * e215
  have a02 : A 0 2 = 0 := by linear_combination (-1) * e012 + (-4/3) * e034 + (1) * e035 + (-2) * e101 + (-4/3) * e134 + (-4/3) * e203 + (2/3) * e204 + (-2) * e213 + (3/2) * e215 + (1/3) * e223 + (1/3) * e224 + (1) * e313 + (-1) * e314
  have a03 : A 0 3 = 0 := by linear_combination (11/4) * e003 + (-3/2) * e004 + (3) * e013 + (-1/4) * e014 + (-1/4) * e024 + (3) * e103 + (-2) * e104 + (1/2) * e113 + (3/2) * e114 + (1/2) * e123 + (-1/2) * e124 + (1/2) * e234 + (1/2) * e334
  have a04 : A 0 4 = 0 := by linear_combination (7/2) * e003 + (-2) * e004 + (7/2) * e013 + (-1/2) * e024 + (4) * e103 + (-3) * e104 + (2) * e114 + (1) * e123 + (-1) * e124 + (1) * e334
  have a05 : A 0 5 = 0 := by linear_combination (11/2) * e003 + (-3) * e004 + (4) * e013 + (3/2) * e014 + (-5/2) * e015 + (-1/2) * e024 + (6) * e103 + (-4) * e104 + (1) * e113 + (3) * e114 + (-1) * e115 + (1) * e123 + (-1) * e124 + (2) * e201 + (1) * e212 + (1) * e234 + (-1) * e235 + (1) * e334
  have a10 : A 1 0 = 0 := by linear_combination (1) * e102
  have a11 : A 1 1 = A 0 0 := by linear_combination (-3/2) * e034 + (1/2) * e101 + (-1/2) * e102 + (-3/2) * e134 + (-1) * e203 + (1/2) * e204 + (-5/2) * e213 + (3/2) * e214 + (3/4) * e215 + (1) * e303 + (-1/2) * e304 + (2) * e313 + (-1) * e314
  have a12 : A 1 2 = 0 := by linear_combination (-3/2) * e012 + (-5) * e034 + (3/2) * e035 + (-9/2) * e101 + (-1/2) * e102 + (-17/2) * e134 + (-5) * e203 + (7/2) * e204 + (-15/2) * e213 + (9/2) * e214 + (9/4) * e215 + (-1) * e223 + (1) * e224 + (2) * e303 + (-3/2) * e304 + (6) * e313 + (-6) * e314 + (1) * e323
  have a13 : A 1 3 = 0 := by linear_combination (-3/2) * e003 + (1) * e004 + (-3/2) * e013 + (1/2) * e024 + (-2) * e103 + (3/2) * e104 + (-1) * e123
  have a14 : A 1 4 = 0 := by linear_combination (-1/2) * e104 + (-1) * e124
  have a15 : A 1 5 = 0 := by linear_combination (-1) * e003 + (3/2) * e004 + (-1/2) * e005 + (1/2) * e013 + (1) * e024 + (-1) * e025 + (-3) * e103 + (1/2) * e104 + (1) * e105 + (-1) * e125 + (1) * e202
  have a20 : A 2 0 = 0 := by linear_combination (-1) * e101
  have a21 : A 2 1 = 0 := by linear_combination (1/2) * e213 + (-1/2) * e214 + (1/4) * e215
  have a22 : A 2 2 = A 0 0 := by linear_combination (-1/2) * e012 + (1/3) * e034 + (1/2) * e035 + (1) * e101 + (4/3) * e134 + (1/3) * e203 + (-2/3) * e204 + (1/2) * e213 + (-3/2) * e214 + (3/4) * e215 + (2/3) * e223 + (-1/3) * e224 + (-1) * e313 + (1) * e314
  have a23 : A 2 3 = 0 := by linear_combination (1) * e003 + (-1/2) * e004 + (3/2) * e013 + (-1/2) * e014 + (1) * e103 + (-1/2) * e104 + (1) * e113
  have a24 : A 2 4 = 0 := by linear_combination (1) * e003 + (-1/2) * e004 + (1) * e013 + (1) * e103 + (-1/2) * e104 + (1) * e114
  have a25 : A 2 5 = 0 := by linear_combination (1) * e013 + (-1) * e014 + (1) * e015 + (1) * e115 + (-1) * e201
  have a30 : A 3 0 = 0 := by linear_combination (-1) * e003 + (1/2) * e004 + (-1) * e013 + (-1) * e103 + (-1/2) * e104 + (1) * e105
  have a31 : A 3 1 = 0 := by linear_combination (-1) * e013 + (1) * e014 + (-1) * e015 + (1) * e201
  have a32 : A 3 2 = 0 := by linear_combination (1) * e003 + (1/2) * e004 + (-1/2) * e005 + (5/2) * e013 + (1) * e024 + (-1) * e025 + (-1) * e103 + (-1/2) * e104 + (1) * e105 + (1) * e202
  have a33 : A 3 3 = A 0 0 := by linear_combination (1/3) * e034 + (3/2) * e101 + (2) * e102 + (-1/2) * e112 + (1/3) * e134 + (1/2) * e135 + (-1/6) * e203 + (-2/3) * e204 + (1/2) * e205 + (-1/2) * e213 + (-1/2) * e214 + (3/4) * e215 + (-1/3) * e223 + (-5/6) * e224 + (1) * e225 + (-1) * e303 + (-1) * e304 + (3/2) * e305 + (1/2) * e314
  have a34 : A 3 4 = 0 := by linear_combination (1) * e012 + (2) * e034 + (-1) * e035 + (3) * e101 + (2) * e134 + (2) * e203 + (-1) * e204 + (3) * e213 + (-1) * e214 + (-3/2) * e215 + (-2) * e313 + (2) * e314
  have a35 : A 3 5 = 0 := by linear_combination (1) * e012 + (7/3) * e034 + (-1) * e035 + (3) * e101 + (3) * e102 + (7/3) * e134 + (4/3) * e203 + (-5/3) * e204 + (1) * e205 + (5/2) * e213 + (-3/2) * e214 + (-3/4) * e215 + (-4/3) * e223 + (-4/3) * e224 + (2) * e225 + (-2) * e303 + (-1) * e304 + (2) * e305 + (-2) * e313 + (2) * e314
  have a40 : A 4 0 = 0 := by linear_combination (-1) * e003 + (1/2) * e005 + (-1/2) * e013
  have a41 : A 4 1 = 0 := by linear_combination (1/2) * e015
  have a42 : A 4 2 = 0 := by linear_combination (-1) * e013 + (1/2) * e025
  have a43 : A 4 3 = 0 := by linear_combination (-1/2) * e012 + (1/2) * e035
  have a44 : A 4 4 = A 0 0 := by linear_combination (-3/2) * e012 + (-5/3) * e034 + (3/2) * e035 + (-3/2) * e101 + (2) * e102 + (-1/2) * e112 + (-5/3) * e134 + (1/2) * e135 + (-13/6) * e203 + (1/3) * e204 + (1/2) * e205 + (-5/2) * e213 + (-1/2) * e214 + (9/4) * e215 + (-1/3) * e223 + (-5/6) * e224 + (1) * e225 + (-1) * e303 + (-1) * e304 + (3/2) * e305 + (1) * e313 + (-1/2) * e314
  have a45 : A 4 5 = 0 := by linear_combination (-1) * e012 + (-1/3) * e034 + (1) * e035 + (-1) * e101 + (3) * e102 + (-1/3) * e134 + (-4/3) * e203 + (-1/3) * e204 + (1) * e205 + (-1/2) * e213 + (-1/2) * e214 + (3/4) * e215 + (-2/3) * e223 + (-2/3) * e224 + (1) * e225 + (-2) * e303 + (-1) * e304 + (2) * e305
  have a50 : A 5 0 = 0 := by linear_combination (1) * e003 + (-1/2) * e004 + (1) * e013
  have a51 : A 5 1 = 0 := by linear_combination (1/2) * e013 + (-1/2) * e014
  have a52 : A 5 2 = 0 := by linear_combination (-1/2) * e003 + (-1/2) * e013 + (-1/2) * e024
  have a53 : A 5 3 = 0 := by linear_combination (-1/2) * e034
  have a54 : A 5 4 = 0 := by linear_combination (1) * e134
  have a55 : A 5 5 = A 0 0 := by linear_combination (-1/2) * e012 + (-3/2) * e034 + (1/2) * e035 + (-5/2) * e102 + (-1/2) * e112 + (-1/2) * e134 + (1/2) * e135 + (-1/2) * e203 + (1/2) * e204 + (-1/2) * e205 + (-3/2) * e213 + (1/2) * e214 + (3/4) * e215 + (1) * e223 + (1/2) * e224 + (-1) * e225 + (2) * e303 + (1/2) * e304 + (-3/2) * e305 + (1) * e313 + (-1/2) * e314
  have b01 : B 0 1 = 0 := by linear_combination (-1) * e012
  have b02 : B 0 2 = 0 := by linear_combination (-1) * e003 + (-1) * e013
  have b03 : B 0 3 = 0 := by linear_combination (-1) * e013
  have b10 : B 1 0 = 0 := by linear_combination (1/2) * e012 + (1) * e034 + (-1/2) * e035 + (3/2) * e101 + (1) * e134 + (-1/2) * e145 + (1) * e203 + (-1/2) * e204 + (3/2) * e213 + (-1/2) * e214 + (-3/4) * e215 + (-1) * e313 + (1) * e314
  have b11 : B 1 1 = B 0 0 := by linear_combination (3/2) * e012 + (2) * e034 + (-3/2) * e035 + (1/2) * e045 + (3) * e101 + (2) * e134 + (-1) * e135 + (2) * e203 + (-1) * e204 + (2) * e213 + (-3/2) * e215 + (-1) * e313 + (1) * e314
  have b12 : B 1 2 = 0 := by linear_combination (-1/2) * e104
  have b13 : B 1 3 = 0 := by linear_combination (1) * e003 + (-1/2) * e004 + (1) * e013 + (1) * e103 + (-1/2) * e104
  have b20 : B 2 0 = 0 := by linear_combination (-2) * e003 + (1) * e004 + (-2) * e014 + (3) * e015 + (-2) * e103 + (1) * e104 + (-1) * e113 + (-1) * e114 + (3/2) * e115 + (-5/2) * e201 + (-1) * e212 + (-1) * e234 + (1) * e235 + (-1/2) * e245
  have b21 : B 2 1 = 0 := by linear_combination (1) * e013 + (-1) * e014 + (3/2) * e015 + (-1) * e201 + (-1) * e212
  have b22 : B 2 2 = B 0 0 := by linear_combination (1) * e012 + (5/2) * e034 + (-1) * e035 + (1/2) * e045 + (2) * e101 + (5/2) * e102 + (1/2) * e112 + (5/2) * e134 + (-1/2) * e135 + (3/2) * e203 + (-3/2) * e204 + (1/2) * e205 + (3) * e213 + (-1) * e214 + (-3/2) * e215 + (-1) * e223 + (-1/2) * e224 + (1) * e225 + (-2) * e303 + (-1/2) * e304 + (3/2) * e305 + (-2) * e313 + (3/2) * e314
  have b23 : B 2 3 = 0 := by linear_combination (-1/2) * e213 + (-1/2) * e214 + (3/4) * e215
  have b30 : B 3 0 = 0 := by linear_combination (-1/4) * e003 + (-1/4) * e004 + (1/4) * e005 + (-1) * e013 + (-1/4) * e024 + (1/2) * e025 + (1/2) * e103 + (3/4) * e104 + (-1/2) * e105 + (-1/2) * e123 + (1/2) * e124 + (1/2) * e125 + (-1/2) * e202 + (-1/2) * e334 + (-1/2) * e345
  have b31 : B 3 1 = 0 := by linear_combination (1) * e003 + (1/2) * e004 + (-1/2) * e005 + (5/2) * e013 + (-1) * e014 + (2) * e015 + (1) * e024 + (-1/2) * e025 + (-1) * e103 + (-1/2) * e104 + (1) * e105 + (-2) * e201 + (1) * e202 + (-1) * e312
  have b32 : B 3 2 = 0 := by linear_combination (-1/2) * e012 + (-1) * e034 + (1/2) * e035 + (-3/2) * e101 + (1/2) * e102 + (-3/2) * e134 + (-1) * e203 + (1/2) * e204 + (-3/2) * e213 + (1/2) * e214 + (3/4) * e215 + (-1/2) * e304 + (1) * e313 + (-1) * e314
  have b33 : B 3 3 = B 0 0 := by linear_combination (3/2) * e012 + (2) * e034 + (-3/2) * e035 + (1/2) * e045 + (7/2) * e101 + (2) * e102 + (1/2) * e112 + (1) * e134 + (-1/2) * e135 + (3/2) * e203 + (-1) * e204 + (1/2) * e205 + (2) * e213 + (-3/2) * e215 + (-1) * e223 + (-1/2) * e224 + (1) * e225 + (-1) * e303 + (-1) * e304 + (3/2) * e305 + (-1) * e313 + (1/2) * e314
  refine ⟨A 0 0, B 0 0, ?_, ?_⟩
  · ext p q
    fin_cases p <;> fin_cases q <;>
      simp [Matrix.one_apply, a01, a02, a03, a04, a05, a10, a11, a12, a13, a14, a15,
        a20, a21, a22, a23, a24, a25, a30, a31, a32, a33, a34, a35, a40, a41, a42, a43, a44, a45,
        a50, a51, a52, a53, a54, a55]
  · ext p q
    fin_cases p <;> fin_cases q <;>
      simp [Matrix.one_apply, b01, b02, b03, b10, b11, b12, b13, b20, b21, b22, b23, b30, b31, b32, b33]

end W298

theorem OMA.solution : type_of% @OMA.S_mo_512412.main := by
  intro H
  have hne : W298.F0 ≠ 0 := by
    intro h0
    have := congrFun (congrFun (congrFun h0 0) 4) 5
    simp [W298.F0] at this
  have halt : ∀ i, (W298.F0 i).transpose = -(W298.F0 i) := by
    intro i
    ext p q
    fin_cases i <;> fin_cases p <;> fin_cases q <;> simp [W298.F0]
  have hdA : W298.A0.det ≠ 0 := by
    simp [W298.A0, Matrix.det_diagonal, Fin.prod_univ_succ]
  have hdB : W298.B0.det ≠ 0 := by
    simp [W298.B0, Matrix.det_diagonal, Fin.prod_univ_succ]
  have hst : ∀ i, W298.A0.transpose * W298.F0 i * W298.A0 = OMA.S_mo_512412.mix W298.B0 W298.F0 i := by
    intro i
    ext p q
    fin_cases i <;> fin_cases p <;> fin_cases q <;>
      simp [W298.A0, W298.B0, W298.F0, OMA.S_mo_512412.mix, Matrix.diagonal_transpose,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.sum_univ_four, Matrix.diagonal_apply]
  obtain ⟨a, b, ha, hb⟩ := H W298.F0 hne halt W298.inf W298.A0 W298.B0 hdA hdB hst
  have h1 := congrFun (congrFun ha 0) 0
  have h2 := congrFun (congrFun ha 3) 3
  simp [W298.A0] at h1 h2
  rw [← h1] at h2
  norm_num at h2
