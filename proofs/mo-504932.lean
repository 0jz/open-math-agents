import OMAStatements.S_mo_504932
import Mathlib

namespace OMA.S_mo_504932

open CategoryTheory

universe v₁ v₂ u₁ u₂

lemma solution_aux : ∀ (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    (F : Cᵒᵖ ⥤ D ⥤ Type v₂),
    (∀ X : Cᵒᵖ, ∃ Y : D, Nonempty (coyoneda.obj (Opposite.op Y) ≅ F.obj X)) →
      (∃ G : C ⥤ D, Nonempty (G.op ⋙ coyoneda ≅ F)) ∧
      (∀ G G' : C ⥤ D, Nonempty (G.op ⋙ coyoneda ≅ F) →
        Nonempty (G'.op ⋙ coyoneda ≅ F) → Nonempty (G ≅ G')) := by
  intro C _ D _ F hrep
  have hff : (coyoneda (C := D)).FullyFaithful := Functor.FullyFaithful.ofFullyFaithful coyoneda
  constructor
  · choose objY he using fun X : C => hrep (Opposite.op X)
    let isoX : ∀ X : C, coyoneda.obj (Opposite.op (objY X)) ≅ F.obj (Opposite.op X) :=
      fun X => Classical.choice (he X)
    let G : C ⥤ D :=
      { obj := objY
        map := fun {X Y} f =>
          (hff.preimage ((isoX Y).hom ≫ F.map f.op ≫ (isoX X).inv)).unop
        map_id := fun X => by
          apply Quiver.Hom.op_inj
          apply hff.map_injective
          simp
        map_comp := fun {X Y Z} f g => by
          apply Quiver.Hom.op_inj
          apply hff.map_injective
          simp }
    refine ⟨G, ⟨NatIso.ofComponents (fun X => isoX X.unop) ?_⟩⟩
    intro X Y f
    change coyoneda.map (G.map f.unop).op ≫ (isoX Y.unop).hom = (isoX X.unop).hom ≫ F.map f
    have hpre : coyoneda.map (G.map f.unop).op =
        (isoX X.unop).hom ≫ F.map f ≫ (isoX Y.unop).inv := by
      simp [G]
    rw [hpre]
    simp
  · rintro G G' ⟨e₁⟩ ⟨e₂⟩
    let e : G.op ⋙ coyoneda ≅ G'.op ⋙ coyoneda := e₁ ≪≫ e₂.symm
    let eop : G.op ≅ G'.op :=
      NatIso.ofComponents (fun X => hff.preimageIso (e.app X)) (fun {X Y} f => by
        apply hff.map_injective
        simpa using e.hom.naturality f)
    exact ⟨NatIso.removeOp eop.symm⟩

end OMA.S_mo_504932

theorem OMA.solution : type_of% @OMA.S_mo_504932.main := OMA.S_mo_504932.solution_aux
