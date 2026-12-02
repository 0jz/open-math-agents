import Mathlib

/-!
# Universal property of categorical quotients

Source: https://mathoverflow.net/questions/193736
Credit: @bufoproover

Let G be a group scheme over S acting on an S-scheme X. All schemes and
morphisms in the quotient universal property are taken over S. A morphism
π : X → Y is a categorical quotient if it is G-invariant and every
G-invariant morphism τ : X → Z factors uniquely as ψ ∘ π for a morphism
ψ : Y → Z. Invariance means that π gives the same composite with the action
map and with the projection G ×ₛ X → X.

An orbit space quotient is a categorical quotient whose geometric fibers
are exactly the orbits of geometric points of X. Explicitly, for every
algebraically closed field K and every geometric point y : Spec K → Y,
give Spec K its S-structure by composing y with Y → S. The set of K-points
of the fiber over y must be a single nonempty orbit: there is a point x of X
over y such that the points over y are exactly the translates of x by the
S-morphisms Spec K → G. This includes the geometric points obtained from
algebraic closures of residue fields.

If an orbit space quotient exists for the action, then every categorical
quotient for that same action is an orbit space quotient.
-/

namespace OMA.S_mo_193736

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

def IsCategoricalQuotient {S : Scheme} (G : Over S) {X Y : Over S}
    [GrpObj G] [ModObj G X] (q : X ⟶ Y) : Prop :=
  ∃ h : (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) ≫ q =
      SemiCartesianMonoidalCategory.snd G X ≫ q,
    Nonempty (IsColimit (Cofork.ofπ q h))

def IsOrbitSpaceQuotient.{u} {S : Scheme.{u}} (G : Over S) {X Y : Over S}
    [GrpObj G] [ModObj G X] (q : X ⟶ Y) : Prop :=
  IsCategoricalQuotient G q ∧
    ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (s : Scheme.Spec.obj (Opposite.op (CommRingCat.of K)) ⟶ S)
      (y : Over.mk s ⟶ Y),
      ∃ x : Over.mk s ⟶ X,
        {x' : Over.mk s ⟶ X | x' ≫ q = y} =
          Set.range (fun g : Over.mk s ⟶ G =>
            CartesianMonoidalCategory.lift g x ≫
              (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X))

theorem main :
    ∀ {S : Scheme} (G X : Over S) [GrpObj G] [ModObj G X],
      (∃ (Z : Over S) (τ : X ⟶ Z), IsOrbitSpaceQuotient G τ) →
        ∀ (Y : Over S) (π : X ⟶ Y),
          IsCategoricalQuotient G π → IsOrbitSpaceQuotient G π := by
  sorry

end OMA.S_mo_193736
