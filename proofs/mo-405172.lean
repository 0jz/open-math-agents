import OMAStatements.S_mo_405172
import Mathlib

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_405172.main := by
  intro V _ _ A _
  refine ⟨fun X Y P f h => h, ?_⟩
  intro T b hb
  let R : OMA.S_mo_405172.Module A := ⟨A, MonObj.mul, MonObj.one_mul A, MonObj.mul_assoc A⟩
  have key : ∀ X : OMA.S_mo_405172.Module A,
      b R ▷ X.obj ≫ X.act = (α_ T A X.obj).hom ≫ T ◁ X.act ≫ b X :=
    fun X => hb R X X.obj X.act X.assoc_act
  refine ⟨(ρ_ T).inv ≫ T ◁ MonObj.one ≫ b R, ?_, ?_⟩
  · intro X
    simp only [comp_whiskerRight, Category.assoc]
    rw [key X, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, X.unit_act]
    simp
  · intro k' hk'
    have h1 : k' ▷ A ≫ MonObj.mul = b R := hk' R
    rw [← h1, whisker_exchange_assoc, MonObj.mul_one]
    simp
