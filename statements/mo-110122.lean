import Mathlib

/-!
# Covering of the torus with simply connected open sets

Source: https://mathoverflow.net/questions/110122
Credit: @bufoproover

Prove that the n-dimensional torus cannot be covered by n simply connected open
sets, but can be covered by n + 1 simply connected open sets.

The dimension n ranges over the natural numbers, including zero. The torus is
the product of n copies of ℝ/ℤ with the product topology. A cover by k sets is
a family of open subsets indexed by `Fin k` (indices from 0 up to but not
including k) whose union is the whole torus. There is no separate distinctness
requirement. Each member must be simply connected in its own subspace topology.
-/

namespace OMA.S_mo_110122

theorem main : ∀ n : ℕ,
    (¬ ∃ U : Fin n → TopologicalSpace.Opens (UnitAddTorus (Fin n)),
      TopologicalSpace.IsOpenCover U ∧ (∀ i, SimplyConnectedSpace ↥(U i))) ∧
    (∃ U : Fin (n + 1) → TopologicalSpace.Opens (UnitAddTorus (Fin n)),
      TopologicalSpace.IsOpenCover U ∧ (∀ i, SimplyConnectedSpace ↥(U i))) := by
  sorry

end OMA.S_mo_110122
