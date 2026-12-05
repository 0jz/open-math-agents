import OMAStatements.S_mo_498843
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498843.main) := by
  classical
  intro h
  have h2 := (h 2).2
  have e1 := congrArg (Polynomial.eval (1 : ℤ)) h2
  have hR : Polynomial.eval (1 : ℤ) (OMA.S_mo_498843.overlapPolynomial 2) = 0 := by
    unfold OMA.S_mo_498843.overlapPolynomial
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_eq_zero
    intro F hF
    rw [Finset.mem_erase] at hF
    have hc : F.card ≠ 0 := by
      intro h0
      exact hF.1 (Finset.card_eq_zero.1 h0)
    simp [hc]
  have hL : Polynomial.eval (1 : ℤ) (OMA.S_mo_498843.distributionPolynomial 2)
      = ((OMA.S_mo_498843.connectedGraphs 2).card : ℤ) - 1 := by
    unfold OMA.S_mo_498843.distributionPolynomial
    simp [Polynomial.eval_finsetSum]
  rw [hL, hR] at e1
  have hcard : 1 < (OMA.S_mo_498843.connectedGraphs 2).card := by
    rw [Finset.one_lt_card]
    refine ⟨⊤, ?_, SimpleGraph.pathGraph 3, ?_, ?_⟩
    · unfold OMA.S_mo_498843.connectedGraphs
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.connected_top⟩
    · unfold OMA.S_mo_498843.connectedGraphs
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.pathGraph_connected 2⟩
    · intro heq
      have h02 : (SimpleGraph.pathGraph 3).Adj 0 2 := by
        rw [← heq]
        show (0 : Fin 3) ≠ 2
        decide
      rw [SimpleGraph.pathGraph_adj] at h02
      rcases h02 with h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  omega
