import OMAStatements.S_arxiv_2109_09215
import Mathlib

private lemma sep {L : Type} [Lattice L] [Finite L] (y x : L) (h : ¬ x ≤ y) : ∃ p ≤ x, SupIrred p ∧ ¬ p ≤ y := by
  classical
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases hi : SupIrred x
    · exact ⟨x, le_rfl, hi, h⟩
    have hn : ¬ IsMin x := fun hm => h ((hm inf_le_left).trans (inf_le_right (a := x) (b := y)))
    unfold SupIrred at hi
    push_neg at hi
    obtain ⟨a,b,he,ha,hb⟩ := hi hn
    have la : a ≤ x := he ▸ le_sup_left
    have lb : b ≤ x := he ▸ le_sup_right
    by_cases ay : a ≤ y
    · obtain ⟨p,hp,hh⟩ := ih b (lt_of_le_of_ne lb (by grind)) (fun byy => h (he ▸ sup_le ay byy))
      exact ⟨p,hp.trans lb,hh⟩
    · obtain ⟨p,hp,hh⟩ := ih a (lt_of_le_of_ne la (by grind)) ay
      exact ⟨p,hp.trans la,hh⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09215.main := by
  rintro L _ _ ⟨a,b,c,h⟩
  have hr : (a ⊓ b) ⊔ (a ⊓ c) ≤ a ⊓ (b ⊔ c) := sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  obtain ⟨p,hp,hi,hn⟩ := sep _ _ (fun hh => h (le_antisymm hh hr))
  refine ⟨p,hi,fun hh => ?_⟩
  rcases hh.2 (hp.trans inf_le_right) with hb | hc
  · exact hn ((le_inf (hp.trans inf_le_left) hb).trans le_sup_left)
  · exact hn ((le_inf (hp.trans inf_le_left) hc).trans le_sup_right)
