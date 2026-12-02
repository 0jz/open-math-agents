import Mathlib

/-!
# Are there a group of mappings from (n-1)-dim space to an (n-1)-sphere guaranteeing the orthogonality of images?

Source: https://mathoverflow.net/questions/122200
Credit: @bufoproover

For each integer n ≥ 2, can one choose a subset V of ℝ^(n − 1) and
n continuous bijections p₁, …, pₙ from that same V onto the unit sphere
S^(n − 1) in ℝ^n, such that for every θ in V the images p₁(θ), …, pₙ(θ)
are pairwise orthogonal?

The subset V is chosen as part of the solution; the spherical-coordinate
box in the source is an example of a parameter domain, not a prescribed
domain. Both V and the sphere carry their subspace topologies, and the
bijections are not required to have continuous inverses. The family is
indexed by Fin n, with index k representing p_(k + 1). Orthogonality means
that the ambient real inner product is zero for every pair of distinct
indices at the same θ. No group structure on the family is required.
-/

namespace OMA.S_mo_122200

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ (V : Set (EuclideanSpace ℝ (Fin (n - 1))))
        (p : Fin n → ↥V → ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)),
        (∀ i : Fin n, Continuous (p i) ∧ Function.Bijective (p i)) ∧
        (∀ (θ : ↥V) (i j : Fin n), i ≠ j →
          inner ℝ (p i θ).1 (p j θ).1 = 0) := by
  sorry

end OMA.S_mo_122200
