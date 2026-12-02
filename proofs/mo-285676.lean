import OMAStatements.S_mo_285676
import Mathlib

namespace W245A

open InnerProductSpace in
theorem sum_bil {ι E F : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (b : OrthonormalBasis ι ℝ E) (q : E ≃ₗᵢ[ℝ] E) (β : E →ₗ[ℝ] E →ₗ[ℝ] F) :
    ∑ j, β (q (b j)) (q (b j)) = ∑ j, β (b j) (b j) := by
  have hrep : ∀ j, q (b j) = ∑ k, (inner ℝ (b k) (q (b j))) • b k := fun j =>
    (b.sum_repr' (q (b j))).symm
  have hcoef : ∀ k l, ∑ j, inner ℝ (b k) (q (b j)) * inner ℝ (b l) (q (b j)) =
      if k = l then (1:ℝ) else 0 := by
    intro k l
    have h1 : ∀ j, inner ℝ (b k) (q (b j)) = inner ℝ (q.symm (b k)) (b j) := by
      intro j
      rw [← q.inner_map_map (q.symm (b k)) (b j)]
      simp
    have h2 : ∀ j, inner ℝ (b l) (q (b j)) = inner ℝ (b j) (q.symm (b l)) := by
      intro j
      rw [real_inner_comm, ← q.inner_map_map (b j) (q.symm (b l))]
      simp
    simp_rw [h1, h2]
    rw [b.sum_inner_mul_inner, q.symm.inner_map_map]
    exact (orthonormal_iff_ite.mp b.orthonormal) k l
  calc ∑ j, β (q (b j)) (q (b j))
      = ∑ j, ∑ k, ∑ l, (inner ℝ (b k) (q (b j)) * inner ℝ (b l) (q (b j))) • β (b k) (b l) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [hrep j]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
          smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [mul_comm]
    _ = ∑ k, ∑ l, (∑ j, inner ℝ (b k) (q (b j)) * inner ℝ (b l) (q (b j))) • β (b k) (b l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_smul]
    _ = ∑ j, β (b j) (b j) := by
        simp_rw [hcoef]
        simp [ite_smul]

end W245A

theorem OMA.solution : type_of% @OMA.S_mo_285676.main := by
  intro n ρ g q hq f hf x
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  set L : OMA.S_mo_285676.Spinors n →L[ℝ] OMA.S_mo_285676.Spinors n :=
    LinearMap.toContinuousLinearMap ((ρ (g : CliffordAlgebra _)).restrictScalars ℝ) with hL
  have hfun : (fun y => ρ (g : CliffordAlgebra _) (f (q.symm y))) = fun y => L (f (q.symm y)) := rfl
  have hder : ∀ e, fderiv ℝ (fun y => ρ (g : CliffordAlgebra _) (f (q.symm y))) x e =
      ρ (g : CliffordAlgebra _) (fderiv ℝ f (q.symm x) (q.symm e)) := by
    intro e
    have h1 : HasFDerivAt (fun y => f (q.symm y))
        ((fderiv ℝ f (q.symm x)).comp (q.symm : _ →L[ℝ] _)) x :=
      (hd (q.symm x)).hasFDerivAt.comp x q.symm.toContinuousLinearEquiv.hasFDerivAt
    have h2 := L.hasFDerivAt.comp x h1
    rw [hfun]
    show fderiv ℝ (⇑L ∘ fun y => f (q.symm y)) x e = _
    rw [h2.fderiv]
    rfl
  set D := fderiv ℝ f (q.symm x)
  let β : OMA.S_mo_285676.Base n →ₗ[ℝ] OMA.S_mo_285676.Base n →ₗ[ℝ] OMA.S_mo_285676.Spinors n :=
    LinearMap.mk₂ ℝ (fun u w => ρ (CliffordAlgebra.ι (OMA.S_mo_285676.euclideanQuadratic n) u) (D w))
      (by intros; simp [map_add])
      (by intros; simp [map_smul])
      (by intros; simp [map_add])
      (by intros; simp [map_smul])
  have key := W245A.sum_bil (EuclideanSpace.basisFun (Fin n) ℝ) q.symm β
  unfold OMA.S_mo_285676.dirac
  simp only [hder]
  have hstep : ∀ j : Fin n,
      ρ (CliffordAlgebra.ι (OMA.S_mo_285676.euclideanQuadratic n) (EuclideanSpace.basisFun (Fin n) ℝ j))
        (ρ (g : CliffordAlgebra _) (D (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j)))) =
      ρ (g : CliffordAlgebra _) (β (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))
        (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))) := by
    intro j
    have := hq (q.symm (EuclideanSpace.basisFun (Fin n) ℝ j))
    simp only [LinearIsometryEquiv.apply_symm_apply] at this
    show _ = ρ (g : CliffordAlgebra _) (ρ (CliffordAlgebra.ι _ _) _)
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, this]
  simp only [hstep, ← map_sum, key]
  rfl
