import Mathlib

/-!
# When do sheaves which are constant along the fibers come from the base?

Source: https://mathoverflow.net/questions/103213
Credit: @bufoproover

Let f : X → Y be a continuous open surjection with (pathwise) connected fibers.
For sheaves valued in a fixed suitable category, the source views sheaves on Y
as a full subcategory of sheaves on X via the fully faithful inverse image
functor. A necessary condition for a sheaf on X to belong to this subcategory
is that its restriction to every fiber be constant. Is this condition sufficient?
Is it sufficient even for the projection F × Y → Y?

Both answers are negative already for sheaves of sets. The statement includes
both connected and path-connected fibers. Every fiber has its subspace topology,
and restriction means inverse image along its inclusion. The restriction must
be isomorphic to a constant sheaf, with the set of values allowed to depend on
the fiber. Coming from the base means being isomorphic to the inverse image of
some sheaf on Y. The trivial fibration is the second projection with the
product topology. Spaces and sets of values are taken in a common universe.
-/

namespace OMA.S_mo_103213

open CategoryTheory

def productProjection.{u} (F Y : TopCat.{u}) : TopCat.of (F × Y) ⟶ Y :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

def fiberwiseConstancySuffices.{u}
    (connected : (T : TopCat.{u}) → Set T → Prop)
    {X Y : TopCat.{u}} (f : X ⟶ Y) : Prop :=
  IsOpenMap (f : X → Y) →
  Function.Surjective (f : X → Y) →
  (∀ y : Y, connected X ((f : X → Y) ⁻¹' {y})) →
  ∀ S : TopCat.Sheaf (Type u) X,
    (∀ y : Y,
      let Z : TopCat.{u} := TopCat.of ↥((f : X → Y) ⁻¹' {y})
      let i : Z ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      (constantSheaf (Opens.grothendieckTopology (Z : Type u)) (Type u)).essImage
        ((TopCat.Sheaf.pullback (Type u) i).obj S)) →
    (TopCat.Sheaf.pullback (Type u) f).essImage S

def fiberwiseConstancyCounterexamples.{u} : Prop :=
  (¬ ∀ (X Y : TopCat.{u}) (f : X ⟶ Y),
    fiberwiseConstancySuffices (fun _ s => IsConnected s) f) ∧
  (¬ ∀ (F Y : TopCat.{u}),
    fiberwiseConstancySuffices (fun _ s => IsConnected s) (productProjection F Y)) ∧
  (¬ ∀ (X Y : TopCat.{u}) (f : X ⟶ Y),
    fiberwiseConstancySuffices (fun _ s => IsPathConnected s) f) ∧
  (¬ ∀ (F Y : TopCat.{u}),
    fiberwiseConstancySuffices (fun _ s => IsPathConnected s) (productProjection F Y))

theorem main : fiberwiseConstancyCounterexamples := by
  sorry

end OMA.S_mo_103213
