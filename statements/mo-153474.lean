import Mathlib

/-!
# Comparing locally ringed spaces and presheaves on Aff

Source: https://mathoverflow.net/questions/153474
Credit: @bufoproover

Let Aff be the full category of affine schemes, with all scheme morphisms
between them. The functor F sends a locally ringed space X to its presheaf
of affine points. Its value at an affine scheme U is the set of locally
ringed space morphisms from U to X. It acts by precomposition in U and by
postcomposition in X. Presheaves are contravariant set-valued functors,
with no sheaf condition imposed. The underlying spaces, rings, and
presheaf values are taken in the same universe Type u.

Q1. Is there a locally ringed space X that is not isomorphic as a locally
ringed space to any scheme, but for which F(X) is naturally isomorphic
to F(Y) for some scheme Y? Here Y is regarded as a locally ringed space
when applying F. The expected answer is yes.

Q2. Is F essentially surjective? That is, is every presheaf on Aff naturally
isomorphic to F(X) for some locally ringed space X? The expected answer is no.
-/

namespace OMA.S_mo_153474

open CategoryTheory AlgebraicGeometry

noncomputable def affinePoints.{u} :
    LocallyRingedSpace.{u} ⥤ (AffineScheme.{u}ᵒᵖ ⥤ Type u) :=
  yoneda ⋙
    (CategoryTheory.Functor.whiskeringLeft
      (AffineScheme.{u}ᵒᵖ) (LocallyRingedSpace.{u}ᵒᵖ) (Type u)).obj
      (AffineScheme.forgetToScheme ⋙ Scheme.forgetToLocallyRingedSpace).op

theorem main :
    let F := affinePoints
    (∃ (X : LocallyRingedSpace) (Y : Scheme),
      (∀ Z : Scheme, ¬ Nonempty (X ≅ Z.toLocallyRingedSpace)) ∧
        Nonempty (F.obj X ≅ F.obj Y.toLocallyRingedSpace)) ∧
    ¬ CategoryTheory.Functor.EssSurj F := by
  sorry

end OMA.S_mo_153474
