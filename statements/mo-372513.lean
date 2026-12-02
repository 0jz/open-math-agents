import Mathlib

/-!
# Szemerédi's regularity lemma

The question asks for an analogue of Szemerédi's regularity lemma for binary operations, and recalls
the lemma as an approximate structure theorem for all large graphs. Formalized here: the lemma for
simple graphs, in its effective form: for `ε > 0` and `l` there is a bound `M` such that every graph
on a finite vertex set with at least `l` vertices has an `ε`-uniform equipartition into at least `l`
and at most `M` parts.

Source: https://mathoverflow.net/questions/372513
-/

namespace OMA.S_mo_372513

theorem main : ∀ (ε : ℝ) (l : ℕ), 0 < ε → ∃ M : ℕ, ∀ (α : Type) [DecidableEq α] [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj], l ≤ Fintype.card α →
    ∃ P : Finpartition (Finset.univ : Finset α),
      P.IsEquipartition ∧ l ≤ P.parts.card ∧ P.parts.card ≤ M ∧ P.IsUniform G ε := by
  sorry

end OMA.S_mo_372513
