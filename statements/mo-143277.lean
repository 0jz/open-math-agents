import Mathlib

/-!
# Preservation of Regularity when inverting morphisms

Source: https://mathoverflow.net/questions/143277
Credit: @bufoproover

Starting with a regular category C and a class W of morphisms in C admitting
a right calculus of fractions, is the resulting category of fractions
C[W⁻¹] regular? The source also asks for references.

A regular category has finite limits, coequalizers of all kernel pairs, and
pullback-stable regular epimorphisms. A regular epimorphism is a coequalizer
of some parallel pair. A right fraction from X to Y is represented by a
span X ← Z → Y with the arrow into X in W. The category of fractions is the
localization at W. The object and morphism universes are independent.

The question gives no expected answer, so the theorem states the affirmative
assertion to be proved or refuted. For background on the calculus of
fractions and its relation to adjoint functors, see Henning Krause,
*Localization theory for triangulated categories*, arXiv:0806.1324, §3.
-/

namespace OMA.S_mo_143277

open CategoryTheory CategoryTheory.Limits

def IsRegularCategory (C : Type*) [Category C] : Prop :=
  HasFiniteLimits C ∧
    (∀ {R X Y : C} (f : X ⟶ Y) (a b : R ⟶ X),
      IsPullback a b f f → HasCoequalizer a b) ∧
    (∀ {P X Y Z : C} (p : P ⟶ X) (q : P ⟶ Y)
      (f : X ⟶ Z) (g : Y ⟶ Z),
      IsPullback p q f g → IsRegularEpi f → IsRegularEpi q)

theorem main :
    ∀ (C : Type*) [Category C] (W : MorphismProperty C)
      [W.HasRightCalculusOfFractions],
      IsRegularCategory C → IsRegularCategory W.Localization := by
  sorry

end OMA.S_mo_143277
