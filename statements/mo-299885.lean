import Mathlib

/-!
# Do non-constant maps specialize to non-constant maps?

Source: https://mathoverflow.net/questions/299885
Credit: @bufoproover

Let R be a discrete valuation ring with fraction field K and residue field k.
Let f : X → Y be a morphism of R-schemes whose generic fibre f_K is
non-constant. Must its special fibre f_k be non-constant? The post gives
a negative answer without additional hypotheses: multiplication by a
uniformizer on the affine line is non-constant over K and constant over k.

The post asks which additional conditions on X and Y suffice, and in
particular whether both being projective over R suffices. For the open-ended
part, one sufficient condition on the schemes is that X be proper and flat
over R with geometrically connected and geometrically reduced fibres, with
no additional condition on Y. The projective subquestion is stated in the
affirmative, without imposing these additional hypotheses.

The generic and special fibres, including the maps between them, are formed
by base change along Spec K → Spec R and Spec k → Spec R, respectively.
Over a field F, constant means that the morphism factors through the
structure map to Spec F followed by an F-rational point of the target.
Projective over R means admitting a closed immersion over R into projective
n-space for some natural number n, including zero. This space is the Proj
of the polynomial ring over R on n + 1 variables of degree one, indexed
from zero through n.
-/

namespace OMA.S_mo_299885

open CategoryTheory AlgebraicGeometry

noncomputable def genericBaseChange (R : Type*) [CommRing R] [IsDomain R] :
    Over (Spec (CommRingCat.of R)) ⥤ Over (Spec (CommRingCat.of (FractionRing R))) :=
  Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))))

noncomputable def specialBaseChange (R : Type*) [CommRing R] [IsLocalRing R] :
    Over (Spec (CommRingCat.of R)) ⥤
      Over (Spec (CommRingCat.of (IsLocalRing.ResidueField R))) :=
  Over.pullback (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))

def ConstantOver {S : Scheme} {X Y : Over S} (f : X ⟶ Y) : Prop :=
  ∃ p : S ⟶ Y.left, p ≫ Y.hom = 𝟙 S ∧ X.hom ≫ p = f.left

noncomputable def projectiveSpaceOver (R : Type*) [CommRing R] (n : ℕ) :
    Over (Spec (CommRingCat.of R)) := by
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  exact Over.mk (Proj.toSpecZero A ≫
    Spec.map (CommRingCat.ofHom ((GradedRing.projZeroRingHom' A).comp MvPolynomial.C)))

def ProjectiveOver (R : Type*) [CommRing R] (X : Over (Spec (CommRingCat.of R))) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpaceOver R n), IsClosedImmersion i.left

theorem main :
    ∀ (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R],
      let S := Spec (CommRingCat.of R)
      let G := genericBaseChange R
      let T := specialBaseChange R
      (∃ (X Y : Over S) (f : X ⟶ Y),
        ¬ ConstantOver (G.map f) ∧ ConstantOver (T.map f)) ∧
      (∀ (X Y : Over S) (f : X ⟶ Y),
        IsProper X.hom → AlgebraicGeometry.Flat X.hom →
        GeometricallyConnected X.hom → GeometricallyReduced X.hom →
        ¬ ConstantOver (G.map f) → ¬ ConstantOver (T.map f)) ∧
      (∀ (X Y : Over S) (f : X ⟶ Y),
        ProjectiveOver R X → ProjectiveOver R Y →
        ¬ ConstantOver (G.map f) → ¬ ConstantOver (T.map f)) := by
  sorry

end OMA.S_mo_299885
