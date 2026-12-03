import OMAStatements.S_arxiv_2002_06164
import Mathlib

open OMA.S_arxiv_2002_06164

private lemma rot {m} (i : Fin m) : (finRotate (m+1)).symm i.succ = i.castSucc := by
  apply (Equiv.symm_apply_eq _).2
  simp

private lemma count {m} (σ : Equiv.Perm (Fin (m+1))) : aeColoopless (hat σ) + 1 = aeLoopless σ := by
  unfold aeColoopless aeLoopless
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i => if σ i ≤ i then 1 else 0)]
  simp only [Fin.not_lt_zero, if_false, zero_add, Fin.le_last, if_true, Nat.add_right_cancel_iff]
  apply Finset.sum_congr rfl
  intro i _
  change (if σ ((finRotate (m+1)).symm i.succ) < i.succ then 1 else 0) = _
  rw [rot]
  simp [Fin.lt_def, Fin.le_def, Nat.lt_succ_iff]

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_06164.main := by
  intro m
  refine ⟨count, fun k => ⟨?_, ?_, ?_⟩⟩
  · intro σ h
    change aeLoopless σ = k+1 at h
    change aeColoopless (hat σ) = k
    have := count σ
    omega
  · intro σ _ τ _ h
    exact mul_right_cancel h
  · intro τ h
    change aeColoopless τ = k at h
    have e : hat (τ * finRotate (m+1)) = τ := by simp [hat]
    refine ⟨_, ?_, e⟩
    change aeLoopless (τ * finRotate (m+1)) = k+1
    rw [← count, e, h]
