import Mathlib

/-!
# Mapping cylinders of fibrations

Source: https://mathoverflow.net/questions/49533
Credit: @bufoproover

For a fibration p : E → B, must the canonical projection q : M_p → B
from its mapping cylinder also be a fibration? The source reports that
this holds for trivial and locally trivial fibrations, and that Strøm
makes q a fibration by giving M_p the subspace topology from its natural
injection into the join E ∗ B. The source asks for a counterexample
without changing the topology and asks separately whether the change is
needed for compactly generated spaces. The statement asserts that an
unrestricted counterexample exists and that the projection is always a
fibration in the compactly generated setting.

In both parts, I is the real interval [0, 1], and M_p has the ordinary
quotient topology on the disjoint union of E × I and B, identifying
(e, 1) with p(e). The projection sends the class of (e, t) to p(e) and
the class of b to b.

A fibration is a continuous map with the Hurewicz homotopy lifting
property: for every allowed parameter space Z, every continuous
homotopy H : Z × I → B and every continuous lift g at time 0 admit a
continuous lift on Z × I that agrees with g at time 0 and projects to H
at every time. In the unrestricted part there are no restrictions on
the spaces. In the compactly generated part, E, B, and the parameter
spaces Z for both maps are compactly generated in the compact Hausdorff
probe sense, with no separation axiom imposed. Lifting is thus tested
internally in that category. The product with I and the quotient
cylinder are already compactly generated, so neither topology is changed.
Within each part the spaces are taken in a common arbitrary universe.
-/

namespace OMA.S_mo_49533

open unitInterval

def cylinderRel {E B : Type*} (p : E → B) (a b : (E × I) ⊕ B) : Prop :=
  ∃ e : E, a = Sum.inl (e, (1 : I)) ∧ b = Sum.inr (p e)

abbrev MappingCylinder {E B : Type*} (p : E → B) :=
  Quot (cylinderRel p)

def cylinderProjection {E B : Type*} (p : E → B) : MappingCylinder p → B :=
  Quot.lift (r := cylinderRel p) (Sum.elim (fun x : E × I => p x.1) id) (by
    rintro a b ⟨e, rfl, rfl⟩
    rfl)

def IsHurewiczFibration.{u} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (admissible : TopCat.{u} → Prop) (p : E → B) : Prop :=
  Continuous p ∧
    ∀ (Z : TopCat.{u}), admissible Z →
      ∀ (g : C(Z, E)) (H : C(Z × I, B)),
        (∀ z : Z, p (g z) = H (z, 0)) →
        ∃ K : C(Z × I, E),
          (∀ z : Z, K (z, 0) = g z) ∧
          (∀ (z : Z) (t : I), p (K (z, t)) = H (z, t))

theorem main : (∃ (E B : TopCat) (p : E → B),
      IsHurewiczFibration (fun _ => True) p ∧
        ¬ IsHurewiczFibration (fun _ => True) (cylinderProjection p)) ∧
    (∀ (E B : TopCat) (p : E → B),
      CompactlyGeneratedSpace E → CompactlyGeneratedSpace B →
        IsHurewiczFibration (fun Z => CompactlyGeneratedSpace Z) p →
          IsHurewiczFibration (fun Z => CompactlyGeneratedSpace Z)
            (cylinderProjection p)) := by
  sorry

end OMA.S_mo_49533
