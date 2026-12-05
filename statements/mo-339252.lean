import Mathlib

/-!
# Closed normal subgroup of a rational free topological group

Source: https://mathoverflow.net/questions/339252
Credit: @bufoproover

Let X be a pointed connected CW complex, and let F₍∗₎(X) be its reduced free
topological group. As a space, F₍∗₎(X) is homotopy equivalent to ΩΣX, the loop
space of the reduced suspension. Let N be a connected closed normal subgroup
of F₍∗₎(X). Suppose there is an embedding of topological groups
h : F₍∗₎(X) → N and that Hᵢ(X; ℤ) is a rational vector space for every i > 0.
Must Hᵢ(N; ℤ) also be a rational vector space for every i > 0, with N regarded
as an ordinary topological space? The statement below is the affirmative claim.

X is Hausdorff and has a CW structure on the whole space, with a chosen
basepoint x₀. The reduced free group is specified by a continuous map from X
sending x₀ to the identity: every continuous map from X to a topological group
sending x₀ to the identity extends uniquely to a continuous homomorphism.
This universal property is taken in the common type universe. The homotopy
equivalence is background, not a separate hypothesis. N has the subspace
topology, and h is a continuous homomorphism that is a homeomorphism onto its
image with the induced topology. Homology is ordinary singular homology
with integer coefficients, in positive natural-number degrees. Being a rational
vector space means that multiplication by each positive integer is bijective
on the integral homology group.
-/

namespace OMA.S_mo_339252

open Topology

def IsReducedFreeTopologicalGroup.{u} {X G : Type u}
    [TopologicalSpace X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (x₀ : X) (j : ContinuousMap X G) : Prop :=
  j x₀ = 1 ∧
    ∀ (K : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      (f : ContinuousMap X K), f x₀ = 1 →
        ∃! lift : ContinuousMonoidHom G K, ∀ x : X, lift (j x) = f x

noncomputable def HasRationalIntegralHomology.{u} (Y : Type u)
    [TopologicalSpace Y] (i : ℕ) : Prop :=
  let A := ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{u} i).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))).obj (TopCat.of Y)
  ∀ m : ℕ, 0 < m → Function.Bijective (fun a : A => m • a)

theorem main :
    ∀ (X G : Type _) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
      [CWComplex (Set.univ : Set X)] (x₀ : X)
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (j : ContinuousMap X G),
      IsReducedFreeTopologicalGroup x₀ j →
      ∀ (N : Subgroup G), N.Normal →
        IsClosed (N : Set G) →
        IsConnected (N : Set G) →
        (∃ h : ContinuousMonoidHom G ↥N, IsEmbedding (fun g : G => h g)) →
        (∀ i : ℕ, 0 < i → HasRationalIntegralHomology X i) →
        ∀ i : ℕ, 0 < i → HasRationalIntegralHomology (↥N) i := by
  sorry

end OMA.S_mo_339252
