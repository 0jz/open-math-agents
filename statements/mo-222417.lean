import Mathlib

/-!
# Connectivity of the group of invertible elements of C(S²) ⊗ A

Source: https://mathoverflow.net/questions/222417
Credit: @bufoproover

For which C⋆-algebras A is the group of invertible elements of C(S²) ⊗ A
connected? The source notes that this holds for every finite-dimensional A
and asks whether it holds exactly when the group of invertible elements
of A is connected.

Here A ranges over all unital complex C⋆-algebras, without any dimension
restriction. The sphere S² is the unit sphere centered at zero in real
Euclidean space with coordinates indexed by Fin 3. The completed spatial
tensor product is realized as the algebra of continuous A-valued functions
on S², with pointwise operations and the supremum norm. In both algebras,
the invertible elements are the two-sided units with the topology inherited
from the algebra norm.

The first conjunct gives the criterion for the classification question:
the unit group of A must be connected and its second homotopy group at
the identity must be trivial. The latter means that for any choice of
basepoint on S², every continuous map carrying that point to the identity
is homotopic to the constant identity map through maps that keep that
point fixed at the identity. The second conjunct records the proposed
equivalence in the affirmative, as posed in the yes/no question.
-/

namespace OMA.S_mo_222417

abbrev S2 : Type := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

theorem main : ∀ (A : Type*) [CStarAlgebra A],
    (ConnectedSpace (ContinuousMap S2 A)ˣ ↔
      ConnectedSpace Aˣ ∧
        (∀ (s : S2) (f : ContinuousMap S2 (Aˣ)), f s = 1 →
          ContinuousMap.HomotopicRel f (ContinuousMap.const S2 (1 : Aˣ)) {s})) ∧
    (ConnectedSpace (ContinuousMap S2 A)ˣ ↔ ConnectedSpace Aˣ) := by
  sorry

end OMA.S_mo_222417
