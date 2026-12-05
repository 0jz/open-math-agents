import OMAStatements.S_mo_194345

open Finset

namespace OMA.S_mo_194345

lemma pair_adj_iff {n : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n} (hab : a ≠ b) :
    (∀ x ∈ ({a, b} : Finset (Fin n)), ∀ y ∈ ({a, b} : Finset (Fin n)),
      x ≠ y → G.Adj x y) ↔ G.Adj a b := by
  constructor
  · intro h
    exact h a (by simp) b (by simp) hab
  · intro h x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact h
    · exact h.symm
    · exact (hxy rfl).elim

lemma card_filters_dual {α : Type*} (s : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ x ∈ s, q x ↔ ¬ p x) :
    (s.filter p).card + (s.filter q).card = s.card := by
  classical
  have he : s.filter q = s.filter (fun x => ¬ p x) := by
    ext x
    simp only [mem_filter]
    exact and_congr_right (h x)
  rw [he]
  exact card_filter_add_card_filter_not p

lemma inner_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    inner G s + inner Gᶜ s = s.card.choose 2 := by
  classical
  rw [inner, inner, ← card_powersetCard]
  refine @card_filters_dual _ _ _ _ ?_ ?_ ?_
  intro e he
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
  rw [pair_adj_iff Gᶜ hab, pair_adj_iff G hab, SimpleGraph.compl_adj]
  simp [hab]

lemma edges_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    numEdges G + numEdges Gᶜ = n.choose 2 := by
  simpa [numEdges] using inner_add_compl G univ

lemma triples_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    oddTriples G + oddTriples Gᶜ = n.choose 3 := by
  classical
  have h : oddTriples G + oddTriples Gᶜ = ((univ : Finset (Fin n)).powersetCard 3).card := by
    unfold oddTriples
    refine @card_filters_dual _ _ _ _ _ _ ?_
    intro s hs
    have hcount := inner_add_compl G s
    rw [(mem_powersetCard.mp hs).2] at hcount
    norm_num at hcount
    simp only [Nat.odd_iff]
    omega
  simpa [card_powersetCard] using h

end OMA.S_mo_194345

open OMA.S_mo_194345

theorem OMA.solution : type_of% @OMA.S_mo_194345.main := by
  classical
  intro n e t he ht
  unfold count
  refine Finset.card_bij (fun G _ => Gᶜ) ?_ ?_ ?_
  · intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG ⊢
    have h₁ := edges_add_compl G
    have h₂ := triples_add_compl G
    exact ⟨by omega, by omega⟩
  · intro G _ H _ heq
    simpa only [compl_compl] using congrArg (fun J : SimpleGraph (Fin n) => Jᶜ) heq
  · intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG
    refine ⟨Gᶜ, ?_, compl_compl G⟩
    simp only [mem_filter, mem_univ, true_and]
    have h₁ := edges_add_compl G
    have h₂ := triples_add_compl G
    exact ⟨by omega, by omega⟩
