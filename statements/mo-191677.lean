import Mathlib

/-!
# Retractions of Yoneda are reflectors, i.e., left adjoints?

Source: https://mathoverflow.net/questions/191677
Credit: @bufoproover

Let C be a locally small category and let y be its Yoneda embedding into
the category of all set-valued presheaves on C. A retraction consists of a
functor s from that presheaf category to C and a specified natural
isomorphism e from s ∘ y to the identity functor on C; strict equality of
the functors is not required.

Must the given s be left adjoint to y with counit equal to the forward
map of e? The negative answer is stated as the failure of this universal
claim for categories with objects in universe u + 1 and with hom types
and presheaf values in universe u, for any universe level u.
-/

namespace OMA.S_mo_191677

open CategoryTheory

abbrev AllYonedaRetractionsAreLeftAdjoints.{u} : Prop :=
  ∀ (C : Type (u + 1)) [Category.{u} C]
    (s : (Cᵒᵖ ⥤ Type u) ⥤ C) (e : (yoneda ⋙ s) ≅ 𝟭 C),
    ∃ a : s ⊣ yoneda, a.counit = e.hom

theorem main : ¬ AllYonedaRetractionsAreLeftAdjoints := by
  sorry

end OMA.S_mo_191677
