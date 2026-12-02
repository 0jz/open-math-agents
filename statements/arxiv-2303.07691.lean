import Mathlib

/-!
# Topologies related to (I)-envelopes

Source: https://arxiv.org/abs/2303.07691
Credit: @bufoproover

Let X be a real or complex Banach space and let X* be its continuous dual.
Is there a single topology τ on X* such that, for every subset A of X*,
the (I)-envelope of A is the τ-closure of the convex hull of A? The topology
need not be locally convex, and no continuity of the vector-space operations
is required. The statement below gives the affirmative answer.

The (I)-envelope is the intersection over all sequences of sets Aₙ indexed
by the positive integers whose union is exactly A. The sets in a sequence
may be empty or overlap. For each sequence, take the weak-star closure of
the convex hull of each Aₙ, form the union of those closures, and take the
norm closure of the convex hull of that union. All these sets are subsets
of the same dual. Convex hulls use real coefficients even when X is complex.
The equality is required for every A, including the empty set and unbounded
sets, with the same τ for a given X.
-/

namespace OMA.S_arxiv_2303_07691

open Set

noncomputable def dualConvexHull {𝕜 : Type} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (A : Set (StrongDual 𝕜 X)) : Set (StrongDual 𝕜 X) :=
  letI : Module ℝ (StrongDual 𝕜 X) :=
    Module.compHom (StrongDual 𝕜 X) (algebraMap ℝ 𝕜)
  convexHull ℝ A

noncomputable def iEnvelope {𝕜 : Type} [RCLike 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (A : Set (StrongDual 𝕜 X)) : Set (StrongDual 𝕜 X) :=
  ⋂ (C : {C : {n : ℕ // 0 < n} → Set (StrongDual 𝕜 X) // (⋃ n, C n) = A}),
    @closure (StrongDual 𝕜 X) inferInstance
      (dualConvexHull (⋃ n, @closure (WeakDual 𝕜 X) inferInstance
        (dualConvexHull (C.val n))))

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X]
      [NormedSpace 𝕜 X] [CompleteSpace X],
      ∃ τ : TopologicalSpace (StrongDual 𝕜 X),
        ∀ A : Set (StrongDual 𝕜 X),
          iEnvelope A = @closure (StrongDual 𝕜 X) τ (dualConvexHull A) := by
  sorry

end OMA.S_arxiv_2303_07691
