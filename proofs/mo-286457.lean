import OMAStatements.S_mo_286457
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.S_mo_286457

open scoped Matrix
open Matrix Module

private theorem map_constantSlice {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A B : Box R) :
    (constantSlice A B).map f = constantSlice (A.map f) (B.map f) := by
  have hsmul (u : R) (M : Box R) :
      f.mapMatrix (u • M) = f u • f.mapMatrix M :=
    Matrix.map_smul' f u M (map_mul f)
  have htrace (M : Box R) : f M.trace = (f.mapMatrix M).trace :=
    AddMonoidHom.map_trace f M
  change f.mapMatrix (constantSlice A B) = constantSlice (f.mapMatrix A) (f.mapMatrix B)
  simp only [constantSlice, map_sub, map_mul, hsmul, htrace, RingHom.map_adjugate]

private theorem eval_normForm (A B : Box ℤ) (x : Fin 3 → ℚ) :
    MvPolynomial.eval₂Hom (Int.castRingHom ℚ) x (normForm A B) =
      (productMatrix (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ)) x).det := by
  let f := MvPolynomial.eval₂Hom (Int.castRingHom ℚ) x
  have hmap (M : Box ℤ) : (M.map MvPolynomial.C).map f = M.map (Int.castRingHom ℚ) := by
    ext i j
    exact MvPolynomial.eval₂Hom_C _ _ _
  have hx : f ∘ MvPolynomial.X = x := by
    funext i
    exact MvPolynomial.eval₂Hom_X' _ _ _
  change f _ = _
  rw [normForm, RingHom.map_det]
  congr 1
  ext i j
  fin_cases i
  · change f ((MvPolynomial.X ᵥ* constantSlice _ _) j) =
      (x ᵥ* constantSlice _ _) j
    rw [f.map_vecMul, hx, map_constantSlice, hmap, hmap]
  · change f ((MvPolynomial.X ᵥ* B.map MvPolynomial.C) j) = (x ᵥ* _) j
    rw [f.map_vecMul, hx, hmap]
  · change f ((MvPolynomial.X ᵥ* A.map MvPolynomial.C) j) = (x ᵥ* _) j
    rw [f.map_vecMul, hx, hmap]

private def orderA (a c : ℚ) : Box ℚ :=
  !![0, 0, 1; 0, -a, 0; 1, 0, -c]

private def orderB (b d : ℚ) : Box ℚ :=
  !![0, 1, 0; 1, b, 0; 0, 0, d]

private def orderC (a b c d : ℚ) : Box ℚ :=
  !![1, 0, 0; 0, -a * c, -a * d; 0, -a * d, -b * d]

private theorem orderA_adjugate (a c : ℚ) :
    (orderA a c).adjugate = !![a * c, 0, a; 0, -1, 0; a, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [orderA, Matrix.adjugate_apply, Matrix.updateRow_apply, Matrix.det_fin_three]

private theorem order_constantSlice (a b c d : ℚ) :
    constantSlice (orderA a c) (orderB b d) = orderC a b c d := by
  rw [constantSlice, orderA_adjugate]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [orderB, orderC, Matrix.trace, Fin.sum_univ_three]
  all_goals ring

-- The product of the two change-of-basis determinants is one by balance.
private theorem constantSlice_changeBasis (A B P Q : Box ℚ) (h : P.det * Q.det = 1) :
    constantSlice (P * A * Q) (P * B * Q) = P * constantSlice A B * Q := by
  let J := Q.adjugate * (A.adjugate * P.adjugate)
  have hJ : (P * A * Q).adjugate = J := by
    simp only [Matrix.adjugate_mul_distrib, J]
  have cancel : Q * J * P = A.adjugate := by
    calc
      Q * J * P = (Q * Q.adjugate) * A.adjugate * (P.adjugate * P) := by
        simp only [J, Matrix.mul_assoc]
      _ = A.adjugate := by
        rw [Matrix.mul_adjugate, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
          Matrix.mul_smul, Matrix.mul_one, smul_smul, h, one_smul]
  have htrace : (J * (P * B * Q)).trace = (A.adjugate * B).trace := by
    calc
      (J * (P * B * Q)).trace = ((J * P * B) * Q).trace := by
        simp only [Matrix.mul_assoc]
      _ = (Q * (J * P * B)).trace := Matrix.trace_mul_comm _ _
      _ = (Q * J * P * B).trace := by simp only [Matrix.mul_assoc]
      _ = (A.adjugate * B).trace := by rw [cancel]
  have hprod : P * B * Q * J * (P * B * Q) = P * (B * A.adjugate * B) * Q := by
    calc
      P * B * Q * J * (P * B * Q) = P * B * (Q * J * P) * B * Q := by
        simp only [Matrix.mul_assoc]
      _ = P * (B * A.adjugate * B) * Q := by rw [cancel]; simp only [Matrix.mul_assoc]
  simp only [constantSlice, hJ, htrace, hprod, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]

section CubicAlgebra

variable {K : Type*} [CommRing K] [Algebra ℚ K]

private noncomputable def slice (r α β : Basis (Fin 3) ℚ K) (k : Fin 3) : Box ℚ :=
  Matrix.of fun i j => r.repr (α i * β j) k

private theorem repr_sum_mul (r s : Basis (Fin 3) ℚ K) (x : Fin 3 → ℚ)
    (z : K) (k : Fin 3) :
    r.repr ((∑ i, x i • s i) * z) k = ∑ i, x i * r.repr (s i * z) k := by
  change r.coord k ((∑ i, x i • s i) * z) =
    ∑ i, x i * r.coord k (s i * z)
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]

private theorem slice_changeBasis (r α β : Basis (Fin 3) ℚ K) (k : Fin 3) :
    slice r α β k = (r.toMatrix α)ᵀ * slice r r r k * r.toMatrix β := by
  have expand (z w : K) :
      r.repr (z * w) k = ∑ i, r.repr z i * r.repr (r i * w) k := by
    simpa only [r.sum_repr] using repr_sum_mul r r (r.repr z) w k
  rw [Matrix.mul_assoc]
  ext i j
  simp only [Matrix.mul_apply, slice, Matrix.of_apply,
    Matrix.transpose_apply, Basis.toMatrix_apply]
  rw [expand (α i) (β j)]
  refine Finset.sum_congr rfl fun l _ => congrArg (r.repr (α i) l * ·) ?_
  rw [mul_comm (r l) (β j), expand]
  simp only [mul_comm (r l)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem repr_of_coords (r : Basis (Fin 3) ℚ K) (u v w : ℚ) :
    r.repr (u • r 0 + v • r 1 + w • r 2) = ![u, v, w] := by
  rw [← r.repr_sum_self ![u, v, w]]
  congr 1
  simp [Fin.sum_univ_three]

private theorem order_slices {r α β : Basis (Fin 3) ℚ K} {a b c d : ℤ} {A B : Box ℤ}
    (h : Represents r α β a b c d A B) :
    slice r r r 0 = orderC a b c d ∧
      slice r r r 1 = orderB b d ∧ slice r r r 2 = orderA a c := by
  have table (i j : Fin 3) :
      r i * r j = orderC a b c d i j • r 0 + orderB b d i j • r 1 +
        orderA a c i j • r 2 := by
    fin_cases i <;> fin_cases j <;>
      simp [orderA, orderB, orderC, h.basis_one, h.omega_theta,
        h.omega_sq, h.theta_sq, sub_eq_add_neg, mul_comm (r 2) (r 1)]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    ext i j
    rw [slice, Matrix.of_apply, table, repr_of_coords]
    rfl

private theorem multiplication_matrix (r α β : Basis (Fin 3) ℚ K) (x : Fin 3 → ℚ)
    (h : constantSlice (slice r α β 2) (slice r α β 1) = slice r α β 0) :
    productMatrix (slice r α β 2) (slice r α β 1) x =
      Algebra.leftMulMatrix r (∑ i, x i • α i) * r.toMatrix β := by
  rw [productMatrix, h, Algebra.leftMulMatrix_apply, linearMap_toMatrix_mul_basis_toMatrix]
  have row (k j : Fin 3) :
      (x ᵥ* slice r α β k) j = r.repr ((∑ i, x i • α i) * β j) k := by
    simpa only [Matrix.vecMul_apply_eq_sum, slice, Matrix.of_apply] using
      (repr_sum_mul r α x (β j) k).symm
  ext i j
  rw [LinearMap.toMatrix_apply]
  change _ = r.repr ((∑ i, x i • α i) * β j) i
  fin_cases i
  · exact row 0 j
  · exact row 1 j
  · exact row 2 j

end CubicAlgebra

end OMA.S_mo_286457

open scoped Matrix
open Matrix Module OMA.S_mo_286457

theorem OMA.solution : type_of% @OMA.S_mo_286457.main := by
  intro A B K _ _ _ r α β a b c d h x
  obtain ⟨C, hC⟩ := h.products
  have hcoords (i j : Fin 3) :
      r.repr (α i * β j) = ![(C i j : ℚ), (B i j : ℚ), (A i j : ℚ)] := by
    rw [hC, repr_of_coords]
  have hA : A.map (Int.castRingHom ℚ) = slice r α β 2 := by
    ext i j
    simp [slice, hcoords]
  have hB : B.map (Int.castRingHom ℚ) = slice r α β 1 := by
    ext i j
    simp [slice, hcoords]
  obtain ⟨h0, h1, h2⟩ := order_slices h
  have hslice : constantSlice (slice r α β 2) (slice r α β 1) = slice r α β 0 := by
    rw [slice_changeBasis r α β 2, slice_changeBasis r α β 1, slice_changeBasis r α β 0,
      h2, h1, h0, constantSlice_changeBasis, order_constantSlice]
    simpa only [Matrix.det_transpose] using h.balanced
  rw [eval_normForm, hA, hB, multiplication_matrix r α β x hslice,
    Matrix.det_mul, ← Algebra.norm_eq_matrix_det]
  have hdet : (r.toMatrix β).det = 1 / (r.toMatrix α).det := by
    apply (eq_div_iff (ne_of_gt h.positive_orientation)).2
    rw [mul_comm, h.balanced]
  simp [hdet, div_eq_mul_inv]
