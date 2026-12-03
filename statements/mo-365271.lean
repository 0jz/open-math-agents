import Mathlib
/-! # Characterize pullback functors among copresheaf-pras
https://mathoverflow.net/questions/365271

A pointwise criterion in the bicategory: the pra must send every evaluation point of the target, by composition, to an evaluation point of the source. No compatibility of the witnesses along arrows is assumed.
-/
namespace OMA.S_mo_365271
open CategoryTheory CategoryTheory.Limits
abbrev restrict {C D : Type} [SmallCategory C] [SmallCategory D] (i : D ⥤ C) := (Functor.whiskeringLeft D C Type).obj i
abbrev ev {C : Type} [SmallCategory C] (c : C) := (evaluation C Type).obj c

def IsPra {C D : Type} [SmallCategory C] [SmallCategory D] (F : (C ⥤ Type) ⥤ (D ⥤ Type)) : Prop := (Over.post (X := ⊤_ (C ⥤ Type)) F).IsRightAdjoint

theorem main : ∀ (C D : Type) [SmallCategory C] [SmallCategory D] (F : (C ⥤ Type) ⥤ (D ⥤ Type)), IsPra F → ((∃ f : D ⥤ C, Nonempty (F ≅ restrict f)) ↔ ∀ d : D, ∃ c : C, Nonempty (F ⋙ ev d ≅ ev c)) := by sorry
end OMA.S_mo_365271
