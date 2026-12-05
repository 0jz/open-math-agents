import Mathlib

/-!
# A formal condition for a functor to preserve compact objects

Source: https://mathoverflow.net/questions/297451
Credit: @bufoproover

The motivating observation is that if the right adjoint R in an adjunction
L ⊣ R is α-accessible, then L preserves α-presentable objects. For an
α-presentable object c and an α-filtered diagram, the adjunction,
preservation of the colimit by R, and α-presentability of c show that
the hom functor out of Lc preserves the colimit.

Call a functor F : A ⥤ B an Ind-cell if, for every category H and every
functor K : H ⥤ A, postcomposition with F takes each existing left Kan
extension of K along H ⥤ Ind H, together with its unit, to a left Kan
extension of K ⋙ F along the same Yoneda embedding.

The proposed claim is that if F : Ind G ⥤ Ind G' is an Ind-cell and
L ⊣ F, then the left Kan lifting of y' ⋙ L along y exists, where y and
y' are the Yoneda embeddings of G and G' into their Ind-completions.
This means there exist a functor T : G' ⥤ G and a natural transformation
η : y' ⋙ L ⟶ T ⋙ y such that for every S : G' ⥤ G, whiskering with y
and precomposing with η gives a bijection from natural transformations
T ⟶ S to natural transformations y' ⋙ L ⟶ S ⋙ y. The unit η need
not be invertible, and no idempotent-completeness assumption is made.

The object and morphism universes of G, G', and H are independent.
At each universe instantiation the Ind-cell condition ranges over all
H in its specified universes. Mathlib's Ind-completion uses filtered
presentations whose indexing categories are small in the morphism
universe of the base category.
-/

namespace OMA.S_mo_297451

open CategoryTheory

theorem main :
    ∀ (G : Type*) (G' : Type*) [Category.{_} G] [Category.{_} G']
      (F : Ind G ⥤ Ind G') (L : Ind G' ⥤ Ind G),
      (L ⊣ F) →
      (∀ (H : Type*) [Category.{_} H] (K : H ⥤ Ind G),
        F.PreservesLeftKanExtension K (@Ind.yoneda H _)) →
      ∃ (T : G' ⥤ G) (η : @Ind.yoneda G' _ ⋙ L ⟶ T ⋙ @Ind.yoneda G _),
        ∀ S : G' ⥤ G,
          Function.Bijective
            (fun θ : T ⟶ S => η ≫ Functor.whiskerRight θ (@Ind.yoneda G _)) := by
  sorry

end OMA.S_mo_297451
