import Mathlib
/-! # Effective action of unbounded operators on subspaces outside their domains of definition
https://mathoverflow.net/questions/483720

Resolvent variational principle in real Hilbert space. Parametrize the operator by its
resolvent R: dom H = range R and H(R y) = y - R y. The condition R y - x ∈ Sᗮ
means that the orthogonal projection of R y is x. -/
namespace OMA.S_mo_483720
open RealInnerProductSpace
open scoped InnerProductSpace
 theorem main : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (R : E →L[ℝ] E) (hs : ∀ u v, ⟪R u, v⟫_ℝ = ⟪u, R v⟫_ℝ)
    (hp : ∀ u ≠ 0, 0 < ⟪R u, u⟫_ℝ) (hc : ‖R‖ ≤ 1)
    (S : Submodule ℝ E) [FiniteDimensional ℝ S] (hout : ¬ (S : Set E) ⊆ Set.range R),
    ∀ x : S, ∃! a : S, R (a : E) - (x : E) ∈ Sᗮ ∧
      IsLeast {q : ℝ | ∃ y : E, R y - (x : E) ∈ Sᗮ ∧ q = ⟪R y, y⟫_ℝ - ‖(x : E)‖ ^ 2}
        (⟪(a : E) - (x : E), (x : E)⟫_ℝ) := by sorry
end OMA.S_mo_483720
