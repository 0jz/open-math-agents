import OMAStatements.S_arxiv_2503_08975
import Mathlib

namespace OMA.S_arxiv_2503_08975

private theorem w_main :
    Disjoint infinite finite ∧
    Finset.Icc 1 191 \ (infinite ∪ finite) = remaining ∧
    remaining.card = 30 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [Finset.disjoint_left]
    intro x hx
    unfold infinite at hx
    unfold finite
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    omega
  · ext x
    unfold infinite finite remaining
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]
    omega

end OMA.S_arxiv_2503_08975

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_08975.main := OMA.S_arxiv_2503_08975.w_main
