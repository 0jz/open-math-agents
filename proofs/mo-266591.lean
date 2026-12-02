import OMAStatements.S_mo_266591
import Mathlib

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def cover : ℕ → V → Finset V
  | 0, v => {v}
  | n+1, v => insert v ((G.neighborFinset v).biUnion (cover n))

private lemma inside {v w : V} (p : G.Walk v w) (n : ℕ) (h : p.length ≤ n) : w ∈ cover G n v := by
  induction n generalizing v w with
  | zero => cases p with
            | nil => simp [cover]
            | cons a p => simp at h
  | succ n ih =>
    cases p with
    | nil => simp [cover]
    | cons a p =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      by_contra h_c; push_neg at h_c
      aesop

private lemma countCover (hd : ∀ w, G.degree w ≤ 3) (n : ℕ) (v : V) : (cover G n v).card ≤ ∑ i ∈ Finset.range (n+1), 3^i := by
  induction n generalizing v with
  | zero => simp [cover]
  | succ n ih =>
    let S := ∑ i ∈ Finset.range (n+1), 3^i
    calc
      _ ≤ ((G.neighborFinset v).biUnion (cover G n)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (∑ w ∈ G.neighborFinset v, (cover G n w).card) + 1 := by gcongr; apply Finset.card_biUnion_le
      _ ≤ (∑ _w ∈ G.neighborFinset v, S) + 1 := by gcongr; apply ih
      _ ≤ 3 * S + 1 := by simp only [Finset.sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree]; gcongr; exact hd v
      _ = _ := by rw [Finset.sum_range_succ']; simp [S, pow_succ, Nat.mul_comm]; rw [Finset.mul_sum]

theorem OMA.solution : type_of% @OMA.S_mo_266591.main := by
  intro V _ _ G _ D v hd hr
  have h : Finset.univ ⊆ cover G D v := by
    intro w _
    obtain ⟨p,hp⟩ := hr w
    exact inside G p D hp
  exact (Finset.card_le_card h).trans (countCover G hd D v)
