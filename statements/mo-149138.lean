import Mathlib

/-!
# Paracompactness and inner product on vector bundles

Source: https://mathoverflow.net/questions/149138
Credit: @bufoproover

Ali Taghavi asks whether the bundle metric theorem has a converse. Let X
be a Hausdorff topological space. Every vector bundle over X admits a
continuous inner product if X is paracompact. If every vector bundle
over X admits a continuous inner product, must X be paracompact?
The source does not propose an answer; the statement is the affirmative
implication.

The bundles are real, locally trivial, and finite-dimensional on each
fiber. A locally constant rank function divides X into clopen strata.
On the stratum of rank n the model fiber is ℝⁿ, with n ranging over all
natural numbers, including zero. The bundle is the disjoint union of
its restrictions to those strata.

A continuous inner product is a symmetric positive-definite bilinear
form on each fiber whose evaluation is jointly continuous on pairs of
vectors in the same fiber. Its induced norm need not equal the auxiliary
norm used to present the fiber topology. The choices on the strata give
a continuous inner product on the whole bundle because the strata are
open. Paracompactness means that every open cover has a locally finite
open refinement that still covers X.
-/

namespace OMA.S_mo_149138

abbrev RankStratum {X : Type*} [TopologicalSpace X]
    (r : LocallyConstant X ℕ) (n : ℕ) :=
  {x : X // r x = n}

theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [T2Space X],
      (∀ (r : LocallyConstant X ℕ) (E : (n : ℕ) → RankStratum r n → Type*)
        [∀ n x, NormedAddCommGroup (E n x)]
        [∀ n x, NormedSpace ℝ (E n x)]
        [∀ n, TopologicalSpace (Bundle.TotalSpace (Fin n → ℝ) (E n))]
        [∀ n, FiberBundle (Fin n → ℝ) (E n)]
        [∀ n, VectorBundle ℝ (Fin n → ℝ) (E n)],
        Nonempty ((n : ℕ) → Bundle.ContinuousRiemannianMetric (Fin n → ℝ) (E n))) →
      ParacompactSpace X := by
  sorry

end OMA.S_mo_149138
