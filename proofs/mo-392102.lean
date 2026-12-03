import OMAStatements.S_mo_392102
import Mathlib

open Module
open scoped TensorProduct Matrix

theorem OMA.solution : type_of% @OMA.S_mo_392102.main := by
  intro S R _ _ d b σ
  dsimp
  constructor
  · intro r s i
    simp [OMA.S_mo_392102.evaluateAll, Basis.constr_apply]
    nth_rw 2 [← b.sum_repr s]
    simp [Finset.sum_mul, mul_right_comm, zsmul_eq_mul]
  · intro h y
    let A := OMA.S_mo_392102.embeddingMatrix b σ
    have he (x : R ⊗[ℤ] S) :
        OMA.S_mo_392102.evaluateAll b σ x = A.mulVec ((b.baseChange R).repr x) := by
      funext i
      simp [OMA.S_mo_392102.evaluateAll, Basis.constr_apply, Matrix.mulVec, dotProduct, A, OMA.S_mo_392102.embeddingMatrix, mul_comm]
    constructor
    · rintro ⟨x, rfl⟩
      intro i
      change A.det ∣ (A.adjugate *ᵥ (OMA.S_mo_392102.evaluateAll b σ x)) i
      rw [he, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact dvd_mul_right _ _
    · intro hy
      let z : Fin d → R := fun j => Classical.choose (hy j)
      have hz : A.adjugate *ᵥ y = A.det • z := funext fun i => Classical.choose_spec (hy i)
      have hz' : A.mulVec z = y := by
        funext i
        apply h
        have hh : A.det • (A.mulVec z) = A.det • y := by
          rw [← Matrix.mulVec_smul, ← hz, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
        exact congrFun hh i
      refine ⟨(b.baseChange R).equivFun.symm z, ?_⟩
      rw [he, ← hz']
      congr 1
      exact (b.baseChange R).equivFun.apply_symm_apply z
