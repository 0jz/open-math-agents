import Mathlib

/-!
# Is the diagonal morphism a strong immersion?

Source: https://mathoverflow.net/questions/101602
Credit: @bufoproover

A strong immersion is a morphism of schemes that factors as an open immersion
followed by a closed immersion. For an arbitrary scheme `X`, is the diagonal
morphism `Δ_X : X ⟶ X × X` a strong immersion?

Here `X × X` is the product in the category of schemes, equivalently the
product over `Spec ℤ`. The diagonal is the map whose composites with both
projections are the identity on `X`. The affirmative statement asks for an
intermediate scheme `Z`, an open immersion `i : X ⟶ Z`, and a closed immersion
`j : Z ⟶ X × X` with `i ≫ j = Δ_X`. No reducedness or quasi-separatedness
assumption is imposed on `X`.
-/

namespace OMA.S_mo_101602

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem main : ∀ X : Scheme,
    ∃ (Z : Scheme) (i : X ⟶ Z) (j : Z ⟶ prod X X),
      IsOpenImmersion i ∧ IsClosedImmersion j ∧
        i ≫ j = prod.lift (𝟙 X) (𝟙 X) := by
  sorry

end OMA.S_mo_101602
