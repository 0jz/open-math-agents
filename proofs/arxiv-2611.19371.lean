import OMAStatements.S_arxiv_2611_19371
import Mathlib

open OMA.S_arxiv_2611_19371

private lemma tail_mono {n : ℕ} (w : Equiv.Perm (Fin n)) (q : Fin n)
    (h : ∀ i j, i < j → w j < w i → i ≤ q) {i j : Fin n}
    (hi : q < i) (hij : i ≤ j) : w i ≤ w j := by
  by_contra! hf
  have hn : i ≠ j := fun e => (ne_of_lt hf) (congrArg w e.symm)
  exact (not_le_of_gt hi) (h i j (lt_of_le_of_ne hij hn) hf)

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19371.main := by
  intro n w q p
  have cell (i j : Fin n) (h : i < j) (h' : w j < w i) : toLex (i, w j) ∈ rothe w :=
    ⟨h', by simpa using h⟩
  constructor
  · rintro ⟨hm, hb⟩
    have bound (i j : Fin n) (h : i < j) (h' : w j < w i) : i < q ∨ i = q ∧ w j ≤ p :=
      Prod.Lex.toLex_le_toLex.mp (hb (cell i j h h'))
    have mon : ∀ {i j : Fin n}, q < i → i ≤ j → w i ≤ w j :=
      tail_mono w q (fun i j h h' => by rcases bound i j h h' with e | ⟨e,_⟩; exact e.le; exact e.le)
    refine ⟨⟨hm.2, by simpa using hm.1⟩, ?_⟩
    rintro ⟨i,j⟩ hj
    apply Prod.Lex.toLex_le_toLex.mpr
    rcases bound i j hj.1 hj.2 with hi | ⟨rfl, hw⟩
    · exact Or.inl hi
    · refine Or.inr ⟨rfl, ?_⟩
      by_contra! hbad
      have hh := mon hm.2 hbad.le
      have he : w (w.symm p) = w j := le_antisymm hh (by simpa using hw)
      exact hbad.ne (w.injective he)
  · rintro ⟨hm,hb⟩
    have bound (i j : Fin n) (h : i < j) (h' : w j < w i) : i < q ∨ i = q ∧ j ≤ w.symm p :=
      Prod.Lex.toLex_le_toLex.mp (hb (show toLex (i,j) ∈ inversions w from ⟨h,h'⟩))
    have mon : ∀ {i j : Fin n}, q < i → i ≤ j → w i ≤ w j :=
      tail_mono w q (fun i j h h' => by rcases bound i j h h' with e | ⟨e,_⟩; exact e.le; exact e.le)
    refine ⟨⟨by simpa using hm.2, hm.1⟩, ?_⟩
    rintro ⟨i,b⟩ hx
    change b < w i ∧ i < w.symm b at hx
    apply Prod.Lex.toLex_le_toLex.mpr
    rcases bound i (w.symm b) hx.2 (by simpa using hx.1) with hi | ⟨rfl, hj⟩
    · exact Or.inl hi
    · exact Or.inr ⟨rfl, by simpa using mon hx.2 hj⟩
