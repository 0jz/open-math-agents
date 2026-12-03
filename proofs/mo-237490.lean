import OMAStatements.S_mo_237490

namespace OMA.P_mo_237490

open OMA.S_mo_237490

theorem disproof : ¬ (type_of% @OMA.S_mo_237490.main) := by
  intro hmain
  let d : Fin 2 → ℝ := ![2, 3]
  have hd : ∀ j, 1 < d j := fun j => by fin_cases j <;> norm_num [d]
  let U : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]
  let V : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, 1]
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  have hU : U * U.conjTranspose = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two]
  have hV : V * V.conjTranspose = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two]
  have hchar : U.charpoly = V.charpoly := by
    have h1 : V = (P * U) * P := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, V, P, Matrix.mul_apply, Fin.sum_univ_two]
    have h2 : P * (P * U) = U := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, P, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h1, Matrix.charpoly_mul_comm, h2]
  have hEq := hmain 2 d hd U V hU hV hchar
  have heval := congr_arg (Polynomial.eval (0 : ℂ)) hEq
  have hdet0 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      Polynomial.eval (0 : ℂ) M.charpoly = M.det := by
    intro M
    change Polynomial.evalRingHom (0 : ℂ) M.charpoly = M.det
    rw [Matrix.charpoly, RingHom.map_det]
    have hm : (Matrix.charmatrix M).map (Polynomial.evalRingHom (0 : ℂ)) = -M := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix, Matrix.scalar_apply]
      · simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
    change ((Matrix.charmatrix M).map (Polynomial.evalRingHom (0 : ℂ))).det = M.det
    rw [hm, Matrix.det_neg, Fintype.card_fin]
    norm_num
  rw [hdet0, hdet0] at heval
  simp only [Matrix.det_fin_two, weighted, U, V, d, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
    Complex.I_re, Complex.I_im] at heval
  have him := congr_arg Complex.im heval
  norm_num at him

end OMA.P_mo_237490

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237490.main) :=
  OMA.P_mo_237490.disproof
