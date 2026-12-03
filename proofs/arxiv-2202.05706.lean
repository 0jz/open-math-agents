import OMAStatements.S_arxiv_2202_05706
import Mathlib

open OMA.S_arxiv_2202_05706

private lemma iter_root {V : Type} {f : V → V} {r : V} (hr : f r = r) (k : ℕ) : f^[k] r = r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, hr, ih]

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_05706.main := by
  intro V _ T w lv hT hsub
  constructor
  · refine ⟨{ toEquiv := w, map_rel_iff' := ?_ }, fun _ => rfl⟩
    intro a b
    change (_ ∧ _ ∨ _ ∧ _) ↔ (_ ∧ _ ∨ _ ∧ _)
    simp [Equiv.symm_apply_apply, and_comm]
  · intro root parent hroot hr hadj hreach
    apply congrArg Nat.card
    congr 1
    funext p
    apply propext
    constructor
    · rintro ⟨hp1, hp2, hd, ha, hw⟩
      refine ⟨hp1, hd, ?_, ha⟩
      rcases hw with hw | ⟨hw, hl⟩
      · exact hw
      · have he := w.injective hw
        rw [he] at hl
        exact False.elim ((lt_irrefl _) hl)
    · rintro ⟨hp1, hd, hw, ha⟩
      refine ⟨hp1, ?_, hd, ha, Or.inl hw⟩
      intro he
      obtain ⟨k, _, hk⟩ := hd
      rw [he, iter_root hr] at hk
      exact hp1 hk.symm
