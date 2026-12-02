import Mathlib
/-! When is the closure of a manifold a manifold with boundary?
https://mathoverflow.net/questions/464331
The example is an open part of the horizontal coordinate plane. At every point
of a regular embedded surface with boundary there must be a regular two-sided
C¹ arc (restrict a regular parametrization to a horizontal line in its model).
-/
namespace OMA.S_mo_464331
open Set Filter Topology
abbrev P := ℝ × ℝ
abbrev Space := P × ℝ
def U : Set P := {p | |p.1| < p.2}
def K : Set P := {p | |p.1| ≤ p.2}
def H : Set P := {p | 0 ≤ p.2}
def surface := U ×ˢ ({0} : Set ℝ)

theorem main : IsOpen U ∧ closure surface = K ×ˢ ({0} : Set ℝ) ∧
    Nonempty (H ≃ₜ ↥(closure surface)) ∧
    (∃ N : Space → Space, Continuous N ∧ ∀ p, N p = ((0,0),1)) ∧
    (0 : Space) ∈ closure surface ∧
    ¬ ∃ (c : ℝ → Space) (v : Space), c 0 = 0 ∧ (∀ᶠ t in 𝓝 0, c t ∈ closure surface) ∧
      HasDerivAt c v 0 ∧ v ≠ 0 := by sorry
end OMA.S_mo_464331
