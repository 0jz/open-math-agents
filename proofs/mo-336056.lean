import OMAStatements.S_mo_336056
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The frame bracket has only the pair [e₂,e₃] = −e₃ and its reverse. Koszul then
leaves only ∇_(e₃)e₂ = e₃ and ∇_(e₃)e₃ = −e₂. In particular, the connection
coefficients are constant in the frame, so their derivatives in the Riemann
formula vanish. The only curvature plane is the y,z plane, with curvature −1.
-/

open OMA.S_mo_336056

private theorem scale_pos (y : ℝ) (i : Fin 4) : 0 < frameScale y i := by
  unfold frameScale
  split
  · exact Real.exp_pos _
  · exact zero_lt_one

private theorem frame_orthonormal (y : ℝ) (i j : Fin 4) :
    frameScale y i * frameScale y j * metric y i j = eta i j := by
  have h : Real.exp (-y) * Real.exp (-y) * Real.exp (2 * y) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show -y + -y + 2 * y = 0 by ring, Real.exp_zero]
  fin_cases i <;> fin_cases j <;>
    norm_num [metric, eta, frameScale, signature, Matrix.diagonal_apply, Fin.ext_iff, h]

private theorem frame_bracket (y : ℝ) (a b c : Fin 4) :
    frameBracket y a b c = if a = 3 then -planeArea b c else 0 := by
  have h : deriv (fun s : ℝ => Real.exp (-s)) y = -Real.exp (-y) := by
    simpa using (hasDerivAt_id y).neg.exp.deriv
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [frameBracket, frameDeriv, frameScale, planeArea, Fin.ext_iff, h,
      deriv_const, neg_div, Real.exp_ne_zero]

private theorem frame_connection (y : ℝ) (a b c : Fin 4) :
    connection y a b c = if b = 3 then -planeArea a c else 0 := by
  rw [connection, frame_bracket, frame_bracket, frame_bracket]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [planeArea, signature, Fin.ext_iff]

private theorem connection_deriv (y : ℝ) (i a b c : Fin 4) :
    frameDeriv i (fun s => connection s a b c) y = 0 := by
  simp only [frame_connection, frameDeriv, deriv_const, ite_self]

private theorem frame_curvature (y : ℝ) (a b c d : Fin 4) :
    curvature y a b c d = -(planeArea a b * planeArea c d) := by
  have products_cancel (j : Fin 4) :
      connection y j d b * connection y a c j -
        connection y j c b * connection y a d j = 0 := by
    by_cases hc : c = 3 <;> by_cases hd : d = 3 <;> simp [frame_connection, hc, hd]
  calc
    curvature y a b c d = signature a *
        (∑ j : Fin 4, if j = 3 then -(planeArea a b * planeArea c d) else 0) := by
      simp only [curvature, connection_deriv, sub_self, zero_add, products_cancel]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = 3 <;> simp [frame_bracket, frame_connection, hj, mul_comm]
    _ = -(planeArea a b * planeArea c d) := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases ha : a = 0
      · subst a
        norm_num [planeArea, Fin.ext_iff]
      · simp [signature, ha]

private theorem frame_ricci (y : ℝ) (b d : Fin 4) :
    ricci y b d = Matrix.diagonal ![0, 0, -1, -1] b d := by
  simp only [ricci, frame_curvature, Fin.sum_univ_four]
  fin_cases b <;> fin_cases d <;>
    norm_num [planeArea, signature, Matrix.diagonal_apply, Fin.ext_iff]

private theorem frame_scalar (y : ℝ) : scalarCurvature y = -2 := by
  simp only [scalarCurvature, Fin.sum_univ_four, frame_ricci]
  change (-1 : ℝ) * 0 + 1 * 0 + 1 * (-1) + 1 * (-1) = -2
  norm_num

/-!
Removing the traces leaves the electric matrix diag(1/3, −1/6, −1/6).
The mixed components C_(kl0j) vanish for spatial j, k, l, so the magnetic
matrix, which is their oriented contraction, is zero.
-/

private theorem electric_matrix (y : ℝ) :
    electric y = Matrix.diagonal ![1 / 3, -1 / 6, -1 / 6] := by
  apply Matrix.ext
  intro i j
  simp only [electric, weyl, frame_curvature, frame_ricci, frame_scalar]
  fin_cases i <;> fin_cases j <;>
    norm_num [eta, signature, planeArea, Matrix.diagonal_apply, Fin.ext_iff, Fin.succ]

private theorem magnetic_component (y : ℝ) (k l j : Fin 3) :
    weyl y k.succ l.succ 0 j.succ = 0 := by
  simp only [weyl, frame_curvature, frame_ricci, frame_scalar]
  fin_cases k <;> fin_cases l <;> fin_cases j <;>
    norm_num [eta, signature, planeArea, Matrix.diagonal_apply, Fin.ext_iff, Fin.succ]

private theorem magnetic_matrix (y : ℝ) : magnetic y = 0 := by
  apply Matrix.ext
  intro i j
  simp [magnetic, magnetic_component]

private theorem complex_matrix (y : ℝ) :
    qMatrix y = Matrix.diagonal ![1 / 3, -1 / 6, -1 / 6] := by
  apply Matrix.ext
  intro i j
  simp only [qMatrix, electric_matrix, magnetic_matrix, Matrix.zero_apply,
    Complex.ofReal_zero, mul_zero, add_zero]
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply]

private theorem petrov_type (y : ℝ) : IsPetrovD (qMatrix y) := by
  refine ⟨-1 / 6, by norm_num, 1, isUnit_one, ?_⟩
  rw [mul_one, one_mul, complex_matrix]
  congr 1
  funext i
  fin_cases i <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_336056.main := by
  intro y
  exact ⟨scale_pos y, frame_orthonormal y, frame_bracket y, frame_connection y,
    frame_curvature y, frame_ricci y, frame_scalar y, electric_matrix y,
    magnetic_matrix y, complex_matrix y, petrov_type y⟩
