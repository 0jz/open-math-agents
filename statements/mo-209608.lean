import Mathlib

/-!
# Space of continuous real-valued functions on $[0,1]^\omega$ with the weak and pointwise topology

Source: https://mathoverflow.net/questions/209608
Credit: @bufoproover

Let $K=[0,1]^\omega$ be the product of copies of the closed real unit interval
indexed by $0,1,2,\ldots$, with the product topology. Let $C(K)$ be the set of
all continuous functions from $K$ to $\mathbb{R}$.

Let $\tau$ be the topology of pointwise convergence on $C(K)$, induced by its
inclusion into the product $\mathbb{R}^K$. Let $\sigma$ be the weak topology
on $C(K)$, the coarsest topology making every real linear functional that is
continuous for the supremum norm continuous.

Are $(C(K),\tau)$ and $(C(K),\sigma)$ homeomorphic? The statement asserts
that no bijection continuous in both directions exists, with no linearity
requirement.
-/

namespace OMA.S_mo_209608

abbrev HilbertCube := ℕ → ↥unitInterval

abbrev RealContinuousMaps := ContinuousMap HilbertCube ℝ

noncomputable def pointwiseTopology : TopologicalSpace RealContinuousMaps :=
  TopologicalSpace.induced (fun (f : RealContinuousMaps) (x : HilbertCube) => f x)
    (inferInstance : TopologicalSpace (HilbertCube → ℝ))

theorem main :
    ¬ Nonempty
      (@Homeomorph RealContinuousMaps (WeakSpace ℝ RealContinuousMaps)
        pointwiseTopology inferInstance) := by
  sorry

end OMA.S_mo_209608
