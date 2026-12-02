import Mathlib

/-!
# ring-valued points of locally ringed spaces

Source: https://mathoverflow.net/questions/10125
Credit: @bufoproover

The ring-valued points functor sends a locally ringed space X to the functor
R ↦ Hom_LRS(Spec R, X). The source motivates failure of fullness using the
completion of a local ring with principal maximal ideal and asks whether
the functor also fails to be faithful.

Show that there are locally ringed spaces X and Y and two distinct morphisms
f, g : X ⟶ Y such that, for every commutative unital ring R and every
morphism p : Spec R ⟶ X of locally ringed spaces, postcomposition with f
and with g gives the same morphism Spec R ⟶ Y. The test rings include the
zero ring. The rings and the carriers of the spaces are taken in the
same universe.

The source suggests looking for an example among one-point locally ringed
spaces. A local ring A in this example means the one-point space with stalk
A, not the affine scheme Spec A. Its R-valued points are the unital ring
maps A → R sending the maximal ideal of A into the nilradical of R.
A local homomorphism A → B acts from the points of the one-point space for
B to those of the one-point space for A by precomposition.
-/

namespace OMA.S_mo_10125

open CategoryTheory AlgebraicGeometry

theorem main :
    ∃ (X Y : LocallyRingedSpace) (f g : X ⟶ Y), f ≠ g ∧
      ∀ (R : CommRingCat) (p : Spec.toLocallyRingedSpace.obj (Opposite.op R) ⟶ X),
        p ≫ f = p ≫ g := by
  sorry

end OMA.S_mo_10125
