import OMAStatements.S_mo_266591
import Mathlib

namespace OMA.S_mo_266591

private lemma walk_rev_step {V : Type} {G : SimpleGraph V} {v w : V} {D : ℕ} :
    ∀ (r : G.Walk w v), r.length ≤ D + 1 →
      w = v ∨ ∃ u : V, (∃ q : G.Walk v u, q.length ≤ D) ∧ G.Adj u w
  | .nil, _ => Or.inl rfl
  | .cons hadj q, hlen =>
    Or.inr ⟨_, ⟨q.reverse, by
      rw [SimpleGraph.Walk.length_reverse]
      simp only [SimpleGraph.Walk.length_cons] at hlen
      omega⟩, hadj.symm⟩

open Classical in
private lemma card_reach_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (hdeg : ∀ w, G.degree w ≤ 3) :
    ∀ D : ℕ, ((Finset.univ : Finset V).filter
      (fun w => ∃ p : G.Walk v w, p.length ≤ D)).card ≤ ∑ i ∈ Finset.range (D + 1), 3 ^ i := by
  intro D
  induction D with
  | zero =>
    have hsub : (Finset.univ : Finset V).filter (fun w => ∃ p : G.Walk v w, p.length ≤ 0) ⊆ {v} := by
      intro w hw
      rw [Finset.mem_filter] at hw
      rcases hw.2 with ⟨p, hp⟩
      rw [Finset.mem_singleton]
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
    calc ((Finset.univ : Finset V).filter (fun w => ∃ p : G.Walk v w, p.length ≤ 0)).card
        ≤ ({v} : Finset V).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton v
      _ = ∑ i ∈ Finset.range 1, 3 ^ i := by simp
  | succ D ih =>
    let B := (Finset.univ : Finset V).filter (fun w => ∃ p : G.Walk v w, p.length ≤ D)
    let B' := (Finset.univ : Finset V).filter (fun w => ∃ p : G.Walk v w, p.length ≤ D + 1)
    have hsub : B' ⊆ insert v (B.biUnion (fun u => G.neighborFinset u)) := by
      intro w hw
      rw [Finset.mem_filter] at hw
      rcases hw.2 with ⟨p, hp⟩
      have hrev_len : p.reverse.length ≤ D + 1 := by rwa [SimpleGraph.Walk.length_reverse]
      rcases walk_rev_step p.reverse hrev_len with rfl | ⟨u, hqu, hadj⟩
      · exact Finset.mem_insert_self w _
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_biUnion]
        refine ⟨u, ?_, ?_⟩
        · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ u, hqu⟩
        · rw [SimpleGraph.mem_neighborFinset]; exact hadj
    have hcard_biUnion : (B.biUnion (fun u => G.neighborFinset u)).card ≤ 3 * B.card := by
      calc (B.biUnion (fun u => G.neighborFinset u)).card
          ≤ ∑ u ∈ B, (G.neighborFinset u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ B, 3 := Finset.sum_le_sum fun u _ => by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u
        _ = 3 * B.card := by simp [mul_comm]
    have hsum_rec : ∑ i ∈ Finset.range (D + 2), 3 ^ i = 1 + 3 * ∑ i ∈ Finset.range (D + 1), 3 ^ i := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      have hrew : ∀ i ∈ Finset.range (D + 1), 3 ^ (i + 1) = 3 * 3 ^ i := fun i _ => pow_succ' 3 i
      rw [Finset.sum_congr rfl hrew, add_comm]
    calc B'.card ≤ (insert v (B.biUnion (fun u => G.neighborFinset u))).card :=
          Finset.card_le_card hsub
      _ ≤ 1 + (B.biUnion (fun u => G.neighborFinset u)).card := by
          have := Finset.card_insert_le v (B.biUnion (fun u => G.neighborFinset u))
          omega
      _ ≤ 1 + 3 * B.card := Nat.add_le_add_left hcard_biUnion 1
      _ ≤ 1 + 3 * ∑ i ∈ Finset.range (D + 1), 3 ^ i :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 3 ih) 1
      _ = ∑ i ∈ Finset.range (D + 2), 3 ^ i := hsum_rec.symm

open Classical in
private lemma main_proof :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : ℕ) (v : V), (∀ w, G.degree w ≤ 3) → (∀ w, ∃ p : G.Walk v w, p.length ≤ D) →
        Fintype.card V ≤ ∑ i ∈ Finset.range (D + 1), 3 ^ i := by
  intro V _ _ G _ D v hdeg hreach
  have huniv : (Finset.univ : Finset V).filter (fun w => ∃ p : G.Walk v w, p.length ≤ D) =
      Finset.univ := by
    ext w
    simp [hreach w]
  have h := card_reach_le G v hdeg D
  rw [huniv, Finset.card_univ] at h
  exact h

end OMA.S_mo_266591

theorem OMA.solution : type_of% @OMA.S_mo_266591.main :=
  OMA.S_mo_266591.main_proof
