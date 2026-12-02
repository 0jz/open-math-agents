import OMAStatements.S_arxiv_2608_24702
import Mathlib

open OMA.S_arxiv_2608_24702

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_24702.main := by
  intro n k _ _ f _ x
  apply congrArg Real.sqrt
  unfold hilbertSchmidtSq
  let e := Fin.consEquiv (fun _ : Fin (k+1) => Fin n)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp [e, Fin.consEquiv, iteratedFDeriv_succ_apply_left, Fin.tail]
  norm_cast
