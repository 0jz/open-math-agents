import Mathlib

/-!
# When are free modules on sheaves of sets quasicoherent?

Source: https://mathoverflow.net/questions/263722
Credit: @bufoproover

Let X be any scheme and E a sheaf of sets on its Zariski space. Define the
free O_X-module on E by sheafifying the presheaf that sends each open U
to the free O_X(U)-module on the set E(U), with restrictions induced by
those of O_X and E. Its stalk at x is the free O_{X,x}-module on E_x.
Equivalently it is f_! f⁻¹ O_X, where f is the projection of the étalé
space of E to X.

For a constant sheaf with value M, this free module is the direct sum of
copies of O_X indexed by M. Thus a locally constant sheaf of sets gives
a locally free, hence quasicoherent, module. The proposed converse is
that quasicoherence of the free O_X-module on E implies that E is
locally constant.

Quasicoherence means admitting local presentations by free sheaves of
modules, without any finiteness requirement. Local constancy means that
every point has a Zariski-open neighborhood U on which the restriction
of E is isomorphic to the sheafification of a constant presheaf. The
constant value may depend on U and may be any set, including the empty
set. The scheme and sheaf values are taken in a common arbitrary universe.
-/

namespace OMA.S_mo_263722

open AlgebraicGeometry CategoryTheory

noncomputable def freeModule.{u} (X : Scheme.{u})
    (E : TopCat.Sheaf (Type u) X.carrier) : SheafOfModules.{u} X.ringCatSheaf :=
  (PresheafOfModules.sheafification
    (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).obj
    ((PresheafOfModules.free X.ringCatSheaf.obj).obj E.obj)

def IsLocallyConstantSheaf.{u} (X : Scheme.{u})
    (E : TopCat.Sheaf (Type u) X.carrier) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    CategoryTheory.Sheaf.IsConstant (J := _)
      ((TopCat.Sheaf.pullback (Type u) U.ι.base).obj E)

theorem main : ∀ (X : Scheme) (E : TopCat.Sheaf (Type _) X.carrier),
    SheafOfModules.IsQuasicoherent (freeModule X E) → IsLocallyConstantSheaf X E := by
  sorry

end OMA.S_mo_263722
