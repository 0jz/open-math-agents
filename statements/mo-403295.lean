import Mathlib.Algebra.Group.End
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.CompactOpen

/-!
# Are nearby crossed homomorphisms from compact Lie groups crossed-conjugate?

Source: https://mathoverflow.net/questions/403295

The groups are finite-dimensional real Lie groups and the source is compact.
The action is a Lie group action by automorphisms, so its evaluation map is
jointly smooth, as in the Lie semidirect product formulation. Crossed
homomorphisms are continuous. Their topology is induced by the compact-open
topology on `C(G, Γ)`. The conclusion says that the crossed-conjugacy class
of each crossed homomorphism is a neighborhood in this subspace.
-/

open scoped Manifold ContDiff Topology

namespace OMA.S_mo_403295

/-- The cocycle identity for a crossed homomorphism with respect to `α`. -/
def IsCrossedHom {G Γ : Type*} [Group G] [Group Γ]
    (α : G →* MulAut Γ) (φ : G → Γ) : Prop :=
  ∀ g h : G, φ (g * h) = φ g * α g (φ h)

theorem main :
    ∀ {G Γ E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] [SecondCountableTopology Γ]
    [ChartedSpace F Γ] [LieGroup 𝓘(ℝ, F) ∞ Γ]
    (α : G →* MulAut Γ)
    (hα : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
      (fun p : G × Γ ↦ α p.1 p.2))
    (φ : C(G, Γ)) (hφ : IsCrossedHom α φ),
    ∀ᶠ ψ : C(G, Γ) in 𝓝 φ, IsCrossedHom α ψ →
      ∃ γ : Γ, ∀ g : G, ψ g = γ⁻¹ * φ g * α g γ := by
  sorry

end OMA.S_mo_403295
