import Mathlib

/-!
# Are regular epi of locale stably epic?

Source: https://mathoverflow.net/questions/180510
Credit: @bufoproover

Is every regular epimorphism of locales a stable epimorphism, meaning that
every pullback of it is an epimorphism, not necessarily a regular one?

Locales are taken in a common universe, in the opposite of the category of
frames. A regular epimorphism is a coequalizer of a parallel pair. For
`f : X ⟶ Y` and an arbitrary base-change map `g : Z ⟶ Y`, a pullback
square has projections `p : P ⟶ X` and `q : P ⟶ Z`. The map tested for
epimorphy is `q`. Dually, the question asks whether pushing out a regular
monomorphism of frames along any frame morphism always gives a monomorphism.

The negative answer is stated: some pullback of a regular epimorphism of
locales fails to be an epimorphism.
-/

namespace OMA.S_mo_180510

open CategoryTheory

theorem main :
    ¬ (∀ (X Y Z P : Locale) (f : X ⟶ Y) (g : Z ⟶ Y)
      (p : P ⟶ X) (q : P ⟶ Z),
      IsRegularEpi f → IsPullback p q f g → Epi q) := by
  sorry

end OMA.S_mo_180510
