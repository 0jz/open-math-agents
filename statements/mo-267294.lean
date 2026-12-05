import Mathlib

/-!
# localization of ringed spaces

Source: https://mathoverflow.net/questions/267294
Credit: @bufoproover

A primed ringed space is a ringed space `X` with a prime system `M`.
For each point `x` of `X`, the fiber `M x` is an arbitrary subset of the
prime spectrum of the stalk at `x`. Empty fibers are allowed.

Given a primed ringed space whose underlying ringed space is a scheme,
what condition on `M` ensures that its Gillam localization is a scheme?
In particular, is it sufficient that every `M x` be Zariski closed in
the prime spectrum of the stalk at `x`?

For the first question, the statement gives one sufficient condition:
there is an open subset `U` of `X` such that `M x` consists of the maximal
ideal of the stalk for `x` in `U` and is empty for `x` outside `U`.
This is not asserted to be a necessary condition. The second question
is stated separately in its affirmative form.

The localization is specified by the universal property in Gillam,
Localization of ringed spaces, arXiv:1103.2139. A ringed-space map
`f : Y ⟶ X` from a locally ringed space is admissible if, at each point
`y` of `Y`, the inverse image of the maximal ideal at `y` under the
stalk map belongs to `M (f y)`. The localization map is admissible,
and each admissible map factors uniquely through it by a morphism of
locally ringed spaces. Being a scheme means being isomorphic as a
locally ringed space to the underlying locally ringed space of a scheme.
-/

namespace OMA.S_mo_267294

open AlgebraicGeometry CategoryTheory

abbrev PrimeSystem (X : RingedSpace) :=
  (x : X) → Set (PrimeSpectrum ↑(X.presheaf.stalk x))

def IsAdmissible {X : RingedSpace} (M : PrimeSystem X)
    (Y : LocallyRingedSpace) (f : Y.toRingedSpace ⟶ X) : Prop :=
  let f₀ := (SheafedSpace.forgetToPresheafedSpace (C := CommRingCat)).map f
  ∀ y : Y,
    PrimeSpectrum.comap (CommRingCat.Hom.hom (f₀.stalkMap y))
      (IsLocalRing.closedPoint ↑(Y.presheaf.stalk y)) ∈ M (f₀.base y)

def IsGillamLocalization {X : RingedSpace} (M : PrimeSystem X)
    (L : LocallyRingedSpace) (π : L.toRingedSpace ⟶ X) : Prop :=
  IsAdmissible M L π ∧
    ∀ (Y : LocallyRingedSpace) (f : Y.toRingedSpace ⟶ X),
      IsAdmissible M Y f →
        ∃! g : Y ⟶ L, LocallyRingedSpace.forgetToSheafedSpace.map g ≫ π = f

def HasOpenMaximalFibers (X : Scheme)
    (M : PrimeSystem X.toLocallyRingedSpace.toRingedSpace) : Prop :=
  ∃ U : X.Opens,
    ∀ (x : X) (p : PrimeSpectrum ↑(X.toLocallyRingedSpace.presheaf.stalk x)),
      p ∈ M x ↔ x ∈ U ∧ p = IsLocalRing.closedPoint ↑(X.toLocallyRingedSpace.presheaf.stalk x)

theorem main :
    ∀ (X : Scheme) (M : PrimeSystem X.toLocallyRingedSpace.toRingedSpace)
      (L : LocallyRingedSpace) (π : L.toRingedSpace ⟶ X.toLocallyRingedSpace.toRingedSpace),
      IsGillamLocalization M L π →
      (HasOpenMaximalFibers X M → Scheme.forgetToLocallyRingedSpace.essImage L) ∧
      ((∀ x : X, IsClosed (M x)) → Scheme.forgetToLocallyRingedSpace.essImage L) := by
  sorry

end OMA.S_mo_267294
