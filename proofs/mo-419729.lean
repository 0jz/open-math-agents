import OMAStatements.S_mo_419729
import Mathlib

namespace OMA.W270

open AlgebraicGeometry CategoryTheory OMA.S_mo_419729

universe u

noncomputable def toVel {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (ω : KaehlerDifferential k A) : Velocity (k := k) A where
  eval _ _ _ D := D ω
  naturality _ _ _ _ _ _ _ _ := rfl

theorem vel_eval {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (w : Velocity (k := k) A) (M : Type u) [AddCommGroup M] [Module A M]
    (D : KaehlerDifferential k A →ₗ[A] M) : w.eval M D = D (w.eval _ LinearMap.id) := by
  have h := w.naturality _ M LinearMap.id D
  simpa using h

theorem vel_ext {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (w : Velocity (k := k) A) : toVel (w.eval _ LinearMap.id) = w := by
  cases w with
  | mk ev nat =>
    simp only [toVel]
    congr
    funext M i1 i2 D
    have h := nat _ M LinearMap.id D
    simpa using h.symm

theorem pullVel_eq {k : Type u} [CommRing k] (F : Frames k) {i j : F.I} (h : F.U j ≤ F.U i)
    (w : Velocity (k := k) (R F i)) :
    pullVelocity F h w = pull F h (w.eval _ LinearMap.id) := by
  letI : Algebra (R F i) (R F j) := (baseMap F h).toRingHom.toAlgebra
  letI : IsScalarTower k (R F i) (R F j) :=
    IsScalarTower.of_algebraMap_eq fun a => ((baseMap F h).commutes a).symm
  exact vel_eval w _ (KaehlerDifferential.map k k (R F i) (R F j))

noncomputable def theEquiv {k : Type u} [CommRing k] (F : Frames k) :
    JetSplitting F ≃ Ehresmann F where
  toFun J := ⟨fun i a b => toVel (J.val i a b), fun i j h a b => J.2 i j h a b⟩
  invFun H := ⟨fun i a b => (H.val i a b).eval _ LinearMap.id, fun i j h a b => by
    have := H.2 i j h a b
    simpa only [pullVel_eq] using this⟩
  left_inv J := rfl
  right_inv H := by
    apply Subtype.ext
    funext i a b
    exact vel_ext _

theorem aux (k : Type u) [CommRing k] (F : Frames k) :
    ∃ equiv : JetSplitting F ≃ Ehresmann F,
      (∀ J i a b (M : Type u) [AddCommGroup M] [Module (R F i) M]
         (D : Forms F i →ₗ[R F i] M), ((equiv J).val i a b).eval M D = D (J.val i a b)) ∧
      (∀ J i (f : R F i) (s : Ix F i → R F i) a,
        covariant F J i (f • s) a = f • covariant F J i s a +
          s a • KaehlerDifferential.D k (R F i) f) := by
  refine ⟨theEquiv F, fun J i a b M _ _ D => rfl, ?_⟩
  intro J i f s a
  simp only [covariant, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, smul_sub,
    Finset.smul_sum, mul_smul]
  abel

end OMA.W270

theorem OMA.solution : type_of% @OMA.S_mo_419729.main := OMA.W270.aux
