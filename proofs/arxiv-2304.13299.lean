import OMAStatements.S_arxiv_2304_13299
import Mathlib
open OMA.S_arxiv_2304_13299
namespace Uncross
variable {V : Type} [Fintype V] [DecidableEq V]
private def pot (D : Clusters V) := (D.map fun A => A.card ^ 2).sum
private lemma decomp (D : Clusters V) {A B : Finset V} (ha : A ∈ D) (hb : B ∈ D) (hne : A ≠ B) : ∃ E, D = A ::ₘ B ::ₘ E := by
  obtain ⟨F,rfl⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨E,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp hb).resolve_left hne.symm)
  exact ⟨_,rfl⟩
private lemma count_cons (A : Finset V) (D : Clusters V) (i j : V) : coverCount (A ::ₘ D) i j = (if i ∈ A ∧ j ∈ A then 1 else 0) + coverCount D i j := by
  unfold coverCount
  split_ifs with h <;> simp [Multiset.filter_cons, h, Nat.add_comm]
private lemma improve (G : SimpleGraph V) (m : ℕ) (a : V → ℕ) (D : Clusters V) (hc : Covers G m a D) : ∃ E, Covers G m a E ∧ laminar E ∧ clusterCost E = clusterCost D := by
  classical
  have upper (F : Clusters V) : pot F ≤ F.card * (Fintype.card V)^2 := by
    induction F using Multiset.induction_on with
    | empty => simp [pot]
    | cons A F ih =>
      have hh := Finset.card_le_univ A
      have hs := Nat.pow_le_pow_left hh 2
      simpa [pot,Nat.add_mul,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using Nat.add_le_add hs ih
  by_cases hl : laminar D
  · exact ⟨D,hc,hl,rfl⟩
  unfold laminar at hl
  push_neg at hl
  obtain ⟨A,ha,B,hb,hab,hba,hdis⟩ := hl
  obtain ⟨F,hF⟩ := decomp D ha hb (fun h => hab (h ▸ le_rfl))
  let E := (A ∪ B) ::ₘ (A ∩ B) ::ₘ F
  have hi : (A ∩ B).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hdis
  have hu : (A ∪ B).Nonempty := (hc.1 A ha).mono Finset.subset_union_left
  have hce : Covers G m a E := by
    constructor
    · intro C hC
      simp only [E,Multiset.mem_cons] at hC
      rcases hC with rfl | rfl | h
      · exact hu
      · exact hi
      · exact hc.1 _ (by simp [hF,h])
    · intro i j hij
      apply (hc.2 i j hij).trans
      apply Nat.add_le_add_left
      simp only [hF,E,count_cons,Finset.mem_inter,Finset.mem_union]
      grind
  have hcard := Finset.card_union_add_card_inter A B
  have hcost : clusterCost E = clusterCost D := by
    simp [E,hF,clusterCost]
    have := hi.card_pos
    have := hu.card_pos
    have := (hc.1 A ha).card_pos
    have := (hc.1 B hb).card_pos
    grind
  have hp : pot D < pot E := by
    have hx : (A ∩ B).card < A.card := Finset.card_lt_card (lt_of_le_of_ne Finset.inter_subset_left (fun h => hab (h ▸ Finset.inter_subset_right)))
    have hy : (A ∩ B).card < B.card := Finset.card_lt_card (lt_of_le_of_ne Finset.inter_subset_right (fun h => hba (h ▸ Finset.inter_subset_left)))
    simp [pot,E,hF]
    nlinarith [Nat.mul_pos (show 0 < A.card - (A ∩ B).card by omega) (show 0 < B.card - (A ∩ B).card by omega), Nat.sub_add_cancel hx.le, Nat.sub_add_cancel hy.le]
  have heq : E.card = D.card := by simp [E,hF]
  have hD := upper D
  have hE := upper E
  rw [heq] at hE
  have dec : E.card * (Fintype.card V)^2 - pot E < D.card * (Fintype.card V)^2 - pot D := by grind
  obtain ⟨T,hT,hlT,ht⟩ := improve G m a E hce
  exact ⟨T,hT,hlT,ht.trans hcost⟩
termination_by D.card * (Fintype.card V)^2 - pot D
decreasing_by exact dec
end Uncross
 theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13299.main := by
  intro V _ _ G
  unfold logCanonicalThreshold packingOptimum
  congr 1
  ext s
  constructor
  · rintro ⟨m,a,D,hm,hc,_,hs⟩
    exact ⟨m,a,D,hm,hc,hs⟩
  · rintro ⟨m,a,D,hm,hc,hs⟩
    obtain ⟨E,he,hl,hcost⟩ := Uncross.improve G m a D hc
    exact ⟨m,a,E,hm,he,hl,by simpa [price,hcost] using hs⟩
