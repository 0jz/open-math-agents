import OMAStatements.S_mo_270095
import Mathlib

namespace OMA.W251
open CategoryTheory Category Limits
open OMA.S_mo_270095

universe u

theorem part1 {A B : Type u} [Groupoid.{u} A] [Groupoid.{u} B] (K : Aᵒᵖ ⥤ Presheaves B) :
    ∃ L, Realizes K L ∧ ∀ L', Realizes K L' → Nonempty (L' ≅ L) := by
  have i1 : uliftYoneda.{u}.HasPointwiseLeftKanExtension ((Groupoid.invEquivalence A).functor ⋙ K) := inferInstance
  have h1 := Presheaf.preservesColimitsOfSize_leftKanExtension.{u,u,u,u,u,u+1,u} ((Groupoid.invEquivalence A).functor ⋙ K)
  have h2 := Presheaf.isExtensionAlongULiftYoneda.{u} ((Groupoid.invEquivalence A).functor ⋙ K)
  refine ⟨uliftYoneda.{u}.leftKanExtension ((Groupoid.invEquivalence A).functor ⋙ K), ⟨?_, ?_⟩, ?_⟩
  · exact h1
  · exact ⟨h2.symm⟩
  · rintro L' ⟨hL, ⟨e⟩⟩
    exact ⟨Presheaf.uniqueExtensionAlongULiftYoneda L' e⟩

theorem part2 {A B : Type u} [Groupoid.{u} A] [Groupoid.{u} B]
    (L : Presheaves A ⥤ Presheaves B) (hL : PreservesColimitsOfSize.{u, u} L) :
    ∃ K : Aᵒᵖ ⥤ Presheaves B, Realizes K L := by
  refine ⟨(Groupoid.invEquivalence A).inverse ⋙ uliftYoneda.{u} ⋙ L, hL, ⟨?_⟩⟩
  exact (Functor.associator (Groupoid.invEquivalence A).functor
      (Groupoid.invEquivalence A).inverse (uliftYoneda.{u} ⋙ L)).symm ≪≫
    Functor.isoWhiskerRight (Groupoid.invEquivalence A).unitIso.symm (uliftYoneda.{u} ⋙ L) ≪≫
    Functor.leftUnitor (uliftYoneda.{u} ⋙ L)

theorem part3 {A B : Type u} [Groupoid.{u} A] [Groupoid.{u} B]
    (R : Presheaves B ⥤ Presheaves A) (hR : PreservesColimitsOfSize.{u, u} R) :
    ∃ K : Aᵒᵖ ⥤ Presheaves B, Realizes K.flip R := by
  obtain ⟨K', hK'⟩ := part2 R hR
  exact ⟨K'.flip, hK'⟩

theorem aux.{v} : type_of% @OMA.S_mo_270095.main.{v} := by
  intro G H X Y _ _ _ _ _ _ A B
  exact ⟨fun K => ⟨part1 K, part1 K.flip⟩, fun L hL => part2 L hL, fun R hR => part3 R hR⟩

end OMA.W251

theorem OMA.solution : type_of% @OMA.S_mo_270095.main := OMA.W251.aux
