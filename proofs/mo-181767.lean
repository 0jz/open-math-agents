import OMAStatements.S_mo_181767
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181767.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · intro v
    revert v
    decide
  · intro v w hvw
    trans (Finset.univ.filter (fun u => OMA.S_mo_181767.cayley.Adj v u ∧
      OMA.S_mo_181767.cayley.Adj w u)).card
    · exact Fintype.card_of_subtype _ (fun u => by simp [SimpleGraph.commonNeighbors])
    · revert v w hvw
      decide
  · intro v w hne hna
    trans (Finset.univ.filter (fun u => OMA.S_mo_181767.cayley.Adj v u ∧
      OMA.S_mo_181767.cayley.Adj w u)).card
    · exact Fintype.card_of_subtype _ (fun u => by simp [SimpleGraph.commonNeighbors])
    · revert v w hne hna
      decide
