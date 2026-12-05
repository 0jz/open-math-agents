import OMAStatements.S_mo_76525
import Mathlib

namespace MO76525

variable {k : Type} [Field k] {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- The matrix of left multiplication by `a` in the group basis. -/
noncomputable def regMat (a : MonoidAlgebra k G) : Matrix G G k :=
  Matrix.of fun g h : G => a.coeff (g * h⁻¹)

lemma regMat_mulVec (a b : MonoidAlgebra k G) :
    (regMat a).mulVec (fun h => b.coeff h) = fun g => (a * b).coeff g := by
  funext g
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype _ _ (by simp)]
  simp [regMat, Matrix.mulVec, dotProduct]

lemma mul_left_cancel_of_inj (a : MonoidAlgebra k G)
    (hinj : Function.Injective (regMat a).mulVec) (c d : MonoidAlgebra k G)
    (hcd : a * c = a * d) : c = d := by
  have h1 : (regMat a).mulVec (fun h => c.coeff h) = (regMat a).mulVec (fun h => d.coeff h) := by
    rw [regMat_mulVec, regMat_mulVec, hcd]
  have h2 := hinj h1
  apply MonoidAlgebra.coeff_injective
  ext g
  exact congrFun h2 g

lemma det_ne_zero_iff (a : MonoidAlgebra k G) :
    (regMat a).det ≠ 0 ↔ ∃ z : MonoidAlgebra k G, z * a = 1 := by
  constructor
  · intro h
    have hu : IsUnit (regMat a) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
    have hinj : Function.Injective (regMat a).mulVec := Matrix.mulVec_injective_iff_isUnit.2 hu
    have hsurj : Function.Surjective (regMat a).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.2 hu
    obtain ⟨v, hv⟩ := hsurj (fun g => (1 : MonoidAlgebra k G).coeff g)
    have hab : a * (MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm v)) = 1 := by
      apply MonoidAlgebra.coeff_injective
      ext g
      have h3 := congrFun (regMat_mulVec a (MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm v))) g
      rw [← h3]
      exact congrFun hv g
    refine ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm v), ?_⟩
    apply mul_left_cancel_of_inj a hinj
    rw [← mul_assoc, hab, one_mul, mul_one]
  · rintro ⟨z, hz⟩ hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    apply hv0
    have hc : a * (MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm v)) = 0 := by
      apply MonoidAlgebra.coeff_injective
      ext g
      have h3 := congrFun (regMat_mulVec a (MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm v))) g
      rw [← h3]
      exact congrFun hv g
    have hc0 : (MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm v) : MonoidAlgebra k G) = 0 := by
      have h4 : z * (a * (MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm v))) = 0 := by
        rw [hc, mul_zero]
      rwa [← mul_assoc, hz, one_mul] at h4
    funext g
    have h5 := congrArg (fun c : MonoidAlgebra k G => c.coeff g) hc0
    exact h5

end MO76525

theorem OMA.solution : type_of% @OMA.S_mo_76525.main := by
  intro p _ G _ _ _ x
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  refine forall_congr' fun y => ?_
  rw [show (Matrix.of fun g h : G => (y * x + 1).coeff (g * h⁻¹)) = MO76525.regMat (y * x + 1)
    from rfl, MO76525.det_ne_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [Ideal.mem_bot, sub_eq_zero] at hz
    rw [mul_add, mul_one, ← mul_assoc]
    exact hz
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [Ideal.mem_bot, sub_eq_zero, ← hz, mul_add, mul_one, mul_assoc]
