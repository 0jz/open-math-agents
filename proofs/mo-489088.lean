import OMAStatements.S_mo_489088
import Mathlib

open scoped ComplexOrder
open CStarModule

theorem OMA.solution : type_of% @OMA.S_mo_489088.main := by
  intro A E _ _ _ _ _ _ _ _ P Q hP hQ D Dadj hadj a ha
  constructor
  · intro x h
    have hcont : Continuous (fun y : E => inner A (D ⟨a • (x : E), h⟩ - a • D x) y) :=
      (CStarModule.continuous_inner (A := A)).comp
        (Continuous.prodMk continuous_const continuous_id)
    have heq : Set.EqOn (fun y : E => inner A (D ⟨a • (x : E), h⟩ - a • D x) y)
        (fun _ => 0) (Q : Set E) := by
      intro y hy
      have h1 := hadj ⟨a • (x : E), h⟩ ⟨y, hy⟩
      have h2 := hadj x ⟨y, hy⟩
      dsimp only at h1 h2
      show inner A (D ⟨a • (x : E), h⟩ - a • D x) y = 0
      rw [CStarModule.inner_sub_left, h1, CStarModule.inner_op_smul_left,
        CStarModule.inner_op_smul_left, h2, sub_self]
    have hall := Continuous.ext_on hQ hcont continuous_const heq
    have hzz : inner A (D ⟨a • (x : E), h⟩ - a • D x) (D ⟨a • (x : E), h⟩ - a • D x) = 0 :=
      congrFun hall _
    exact sub_eq_zero.mp (CStarModule.inner_self.mp hzz)
  · intro L
    refine ⟨{ toFun := fun x => D ⟨L a x.val, x.property.1⟩ - L a (D ⟨x.val, x.property.2⟩)
              map_add' := ?_
              map_smul' := ?_ }, fun x => rfl, ?_⟩
    · intro x y
      have e1 : (⟨L a (x + y).val, (x + y).property.1⟩ : P)
          = ⟨L a x.val, x.property.1⟩ + ⟨L a y.val, y.property.1⟩ := Subtype.ext (by simp)
      have e2 : (⟨(x + y).val, (x + y).property.2⟩ : P)
          = ⟨x.val, x.property.2⟩ + ⟨y.val, y.property.2⟩ := Subtype.ext (by simp)
      simp only [e1, e2, map_add]
      abel
    · intro c x
      have e1 : (⟨L a (c • x).val, (c • x).property.1⟩ : P)
          = c • ⟨L a x.val, x.property.1⟩ := Subtype.ext (by simp)
      have e2 : (⟨(c • x).val, (c • x).property.2⟩ : P)
          = c • ⟨x.val, x.property.2⟩ := Subtype.ext (by simp)
      simp only [e1, e2, map_smul, RingHom.id_apply, smul_sub]
    · intro C' hC'
      refine LinearMap.ext fun x => ?_
      rw [hC' x]
      rfl
