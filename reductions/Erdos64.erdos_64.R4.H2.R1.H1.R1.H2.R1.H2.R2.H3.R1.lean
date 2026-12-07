import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2
import Mathlib

/-!
# Three clean theta alternatives in the repeated-two-path girth-twelve case

The cases retain all original geometric, order, automorphism and triple-support
premises. Failure of two-path uniqueness is replaced by a concrete clean theta
with arm lengths (2,10,10), (3,9,9), or (5,7,7). These three cases remain open.
Cubic degree and girth first give one common path; four shared edges give C16.
The possible six-edge overlap is reduced to one of the three smaller types:
transitivity moves two supports sharing an interior two-path to a theta branch,
forcing a fourth C12. Its interval intersections force a smaller overlap.
All auxiliary definitions are local to the extraction lemma below.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open SimpleGraph Function
open Fin.NatCast

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 1000000 in
lemma extract_clean_theta_three {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y) (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hfail : ¬ ∀ C D : (cycleGraph 12).Copy G,
      C 0 = D 0 → C 1 = D 1 → C 2 = D 2 → Set.range C = Set.range D) :
    ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5) ∧
      ∃ A B : (cycleGraph 12).Copy G,
        (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
        (∀ i : Fin 12, i.val ≤ l → A i = B i) := by

  /- Intersections of shortest dodecagons in graphs of maximum degree three.
  Only the finite cyclic-membership combinatorics are specialized to length 12.
  No two-path uniqueness or transitivity hypothesis is used. -/


  /- Distinct paths cannot have total length smaller than the girth. -/
  have CI_paths_eq_of_add_lt_girth {V : Type} {G : SimpleGraph V} {g : ℕ}
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → g ≤ r.length)
      {x y : V} {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath)
      (hsmall : p.length + q.length < g) : p = q := by
    by_contra hne
    obtain ⟨v, _, _, r, hr, hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
    have := hmin v r hr
    omega

  have CI_step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide
  have CI_prev_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 11) := by decide
  have CI_next_prev_ne : ∀ i : Fin 12, i + 1 ≠ i + 11 := by decide

  let CI_forward (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s + (d : Fin 12)) :=
    Nat.rec (motive := fun d => (cycleGraph 12).Walk s (s + (d : Fin 12)))
      (Walk.nil.copy rfl (by simp))
      (fun d p => p.concat (by simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_assoc] using (show ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) from by decide) (s + (d : Fin 12))))

  have CI_forward_length (s : Fin 12) (d : ℕ) : (CI_forward s d).length = d := by
    induction d with
    | zero => simp [CI_forward]
    | succ d ih => simp [CI_forward, ih]

  have CI_arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
  have CI_short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide

  have CI_exists_short_base_walk (i j : Fin 12) :
      ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
    rcases CI_short_direction i j with hf | hr
    · exact ⟨(CI_forward i (j - i).val).copy rfl (CI_arc_ends i j), by simpa [CI_forward_length] using hf⟩
    · exact ⟨((CI_forward j (i - j).val).copy rfl (CI_arc_ends j i)).reverse, by simpa [CI_forward_length] using hr⟩

  have CI_exists_short_walk {V : Type} {G : SimpleGraph V}
      (C : (cycleGraph 12).Copy G) {x y : V} (hx : x ∈ Set.range C) (hy : y ∈ Set.range C) :
      ∃ p : G.Walk x y, p.length ≤ 6 ∧ ∀ v ∈ p.support, v ∈ Set.range C := by
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    obtain ⟨p, hp⟩ := CI_exists_short_base_walk i j
    refine ⟨p.map C.toHom, by simpa [CI_forward_length] using hp, ?_⟩
    intro v hv
    simp only [Walk.support_map, List.mem_map] at hv
    obtain ⟨k, _, rfl⟩ := hv
    exact ⟨k, rfl⟩

  /- Cubic degree prevents an isolated common vertex of two displayed cycles. -/
  have CI_common_vertex_has_common_neighbor {V : Type} [Fintype V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v ≤ 3) (C D : (cycleGraph 12).Copy G)
      (i : Fin 12) (hi : C i ∈ Set.range D) :
      C (i+1) ∈ Set.range D ∨ C (i+11) ∈ Set.range D := by
    classical
    by_contra hn
    push Not at hn
    obtain ⟨j, hj⟩ := hi
    have hc : C (i+1) ≠ C (i+11) := fun h => CI_next_prev_ne i (C.injective h)
    have hd : D (j+1) ≠ D (j+11) := fun h => CI_next_prev_ne j (D.injective h)
    have hcn : ∀ k, C (i+1) ≠ D k := by intro k h; exact hn.1 ⟨k, h.symm⟩
    have hcp : ∀ k, C (i+11) ≠ D k := by intro k h; exact hn.2 ⟨k, h.symm⟩
    let N : Finset V := {C (i+1), C (i+11), D (j+1), D (j+11)}
    have hN : N.card = 4 := by simp [N, hc, hd, hcn, hcp]
    have hsub : N ⊆ G.neighborFinset (C i) := by
      intro x hx
      simp only [N, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr (C.toHom.map_rel' (CI_step_adj i))
      · exact (G.mem_neighborFinset _ _).mpr (C.toHom.map_rel' (CI_prev_adj i))
      · rw [← hj]
        exact (G.mem_neighborFinset _ _).mpr (D.toHom.map_rel' (CI_step_adj j))
      · rw [← hj]
        exact (G.mem_neighborFinset _ _).mpr (D.toHom.map_rel' (CI_prev_adj j))
    have hc := Finset.card_le_card hsub
    have hb := hdeg (C i)
    change (G.neighborFinset (C i)).card ≤ 3 at hb
    omega

  /- The support intersection is exactly one consecutive interval with 1--6 edges. -/
  let CI_IntervalPattern (p : Fin 12 → Bool) : Prop :=
    ∃ s : Fin 12, ∃ l : Fin 7, 1 ≤ l.val ∧ ∀ i : Fin 12,
      p i = true ↔ (i-s).val ≤ l.val


  have CI_exists_boundary (p : Fin 12 → Bool)
      (hsome : ∃ i, p i = true) (hmissing : ∃ i, p i = false) :
      ∃ s, p s = true ∧ p (s+11) = false := by
    by_contra hn
    push Not at hn
    have hclosed : ∀ i, p i = true → p (i+11) = true := by
      intro i hi
      exact Bool.eq_true_of_not_eq_false (hn i hi)
    obtain ⟨i, hi⟩ := hsome
    have hstep : ∀ i j : Fin 12, (i-j)+11 = i-(j+1) := by decide
    have hiter : ∀ n : ℕ, p (i-(n : Fin 12)) = true := by
      intro n
      induction n with
      | zero => simpa using hi
      | succ n ih =>
        have h := hclosed (i-(n : Fin 12)) ih
        rw [hstep] at h
        simpa only [Nat.cast_add, Nat.cast_one] using h
    have hend : ∀ i j : Fin 12, i-(((i-j).val : Fin 12)) = j := by decide
    obtain ⟨j, hj⟩ := hmissing
    have h := hiter (i-j).val
    rw [hend] at h
    simp_all

  have CI_normalized_interval (p : Fin 12 → Bool)
      (h0 : p 0 = true) (h11 : p 11 = false)
      (hlocal : ∀ i, p i = true → p (i+1) = true ∨ p (i+11) = true)
      (hgap : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
        p i = true → p (i+1) = false → p (i+(k.val : Fin 12)) = true → False) :
      ∃ l : Fin 7, 1 ≤ l.val ∧ ∀ i : Fin 12, p i = true ↔ i.val ≤ l.val := by
    have h10 : p 10 = false := by
      by_contra hn
      exact hgap 10 2 (by decide) (Bool.eq_true_of_not_eq_false hn) h11 h0
    have h9 : p 9 = false := by
      by_contra hn
      exact hgap 9 3 (by decide) (Bool.eq_true_of_not_eq_false hn) h10 h0
    have h8 : p 8 = false := by
      by_contra hn
      exact hgap 8 4 (by decide) (Bool.eq_true_of_not_eq_false hn) h9 h0
    have h7 : p 7 = false := by
      by_contra hn
      exact hgap 7 5 (by decide) (Bool.eq_true_of_not_eq_false hn) h8 h0
    have h1 : p 1 = true := by
      rcases hlocal 0 h0 with h | h
      · exact h
      · simp_all
    by_cases h2 : p 2 = true
    ·
      by_cases h3 : p 3 = true
      ·
        by_cases h4 : p 4 = true
        ·
          by_cases h5 : p 5 = true
          ·
            by_cases h6 : p 6 = true
            · refine ⟨6, by decide, ?_⟩
              intro i
              fin_cases i
              · change p 0 = true ↔ (0 : ℕ) ≤ 6
                rw [h0]
                decide
              · change p 1 = true ↔ (1 : ℕ) ≤ 6
                rw [h1]
                decide
              · change p 2 = true ↔ (2 : ℕ) ≤ 6
                rw [h2]
                decide
              · change p 3 = true ↔ (3 : ℕ) ≤ 6
                rw [h3]
                decide
              · change p 4 = true ↔ (4 : ℕ) ≤ 6
                rw [h4]
                decide
              · change p 5 = true ↔ (5 : ℕ) ≤ 6
                rw [h5]
                decide
              · change p 6 = true ↔ (6 : ℕ) ≤ 6
                rw [h6]
                decide
              · change p 7 = true ↔ (7 : ℕ) ≤ 6
                rw [h7]
                decide
              · change p 8 = true ↔ (8 : ℕ) ≤ 6
                rw [h8]
                decide
              · change p 9 = true ↔ (9 : ℕ) ≤ 6
                rw [h9]
                decide
              · change p 10 = true ↔ (10 : ℕ) ≤ 6
                rw [h10]
                decide
              · change p 11 = true ↔ (11 : ℕ) ≤ 6
                rw [h11]
                decide
            · have h6f : p 6 = false := Bool.eq_false_of_not_eq_true h6
              refine ⟨5, by decide, ?_⟩
              intro i
              fin_cases i
              · change p 0 = true ↔ (0 : ℕ) ≤ 5
                rw [h0]
                decide
              · change p 1 = true ↔ (1 : ℕ) ≤ 5
                rw [h1]
                decide
              · change p 2 = true ↔ (2 : ℕ) ≤ 5
                rw [h2]
                decide
              · change p 3 = true ↔ (3 : ℕ) ≤ 5
                rw [h3]
                decide
              · change p 4 = true ↔ (4 : ℕ) ≤ 5
                rw [h4]
                decide
              · change p 5 = true ↔ (5 : ℕ) ≤ 5
                rw [h5]
                decide
              · change p 6 = true ↔ (6 : ℕ) ≤ 5
                rw [h6f]
                decide
              · change p 7 = true ↔ (7 : ℕ) ≤ 5
                rw [h7]
                decide
              · change p 8 = true ↔ (8 : ℕ) ≤ 5
                rw [h8]
                decide
              · change p 9 = true ↔ (9 : ℕ) ≤ 5
                rw [h9]
                decide
              · change p 10 = true ↔ (10 : ℕ) ≤ 5
                rw [h10]
                decide
              · change p 11 = true ↔ (11 : ℕ) ≤ 5
                rw [h11]
                decide
          · have h5f : p 5 = false := Bool.eq_false_of_not_eq_true h5
            have h6f : p 6 = false := by
              by_contra hn
              exact hgap 4 2 (by decide) h4 h5f (Bool.eq_true_of_not_eq_false hn)
            refine ⟨4, by decide, ?_⟩
            intro i
            fin_cases i
            · change p 0 = true ↔ (0 : ℕ) ≤ 4
              rw [h0]
              decide
            · change p 1 = true ↔ (1 : ℕ) ≤ 4
              rw [h1]
              decide
            · change p 2 = true ↔ (2 : ℕ) ≤ 4
              rw [h2]
              decide
            · change p 3 = true ↔ (3 : ℕ) ≤ 4
              rw [h3]
              decide
            · change p 4 = true ↔ (4 : ℕ) ≤ 4
              rw [h4]
              decide
            · change p 5 = true ↔ (5 : ℕ) ≤ 4
              rw [h5f]
              decide
            · change p 6 = true ↔ (6 : ℕ) ≤ 4
              rw [h6f]
              decide
            · change p 7 = true ↔ (7 : ℕ) ≤ 4
              rw [h7]
              decide
            · change p 8 = true ↔ (8 : ℕ) ≤ 4
              rw [h8]
              decide
            · change p 9 = true ↔ (9 : ℕ) ≤ 4
              rw [h9]
              decide
            · change p 10 = true ↔ (10 : ℕ) ≤ 4
              rw [h10]
              decide
            · change p 11 = true ↔ (11 : ℕ) ≤ 4
              rw [h11]
              decide
        · have h4f : p 4 = false := Bool.eq_false_of_not_eq_true h4
          have h5f : p 5 = false := by
            by_contra hn
            exact hgap 3 2 (by decide) h3 h4f (Bool.eq_true_of_not_eq_false hn)
          have h6f : p 6 = false := by
            by_contra hn
            exact hgap 3 3 (by decide) h3 h4f (Bool.eq_true_of_not_eq_false hn)
          refine ⟨3, by decide, ?_⟩
          intro i
          fin_cases i
          · change p 0 = true ↔ (0 : ℕ) ≤ 3
            rw [h0]
            decide
          · change p 1 = true ↔ (1 : ℕ) ≤ 3
            rw [h1]
            decide
          · change p 2 = true ↔ (2 : ℕ) ≤ 3
            rw [h2]
            decide
          · change p 3 = true ↔ (3 : ℕ) ≤ 3
            rw [h3]
            decide
          · change p 4 = true ↔ (4 : ℕ) ≤ 3
            rw [h4f]
            decide
          · change p 5 = true ↔ (5 : ℕ) ≤ 3
            rw [h5f]
            decide
          · change p 6 = true ↔ (6 : ℕ) ≤ 3
            rw [h6f]
            decide
          · change p 7 = true ↔ (7 : ℕ) ≤ 3
            rw [h7]
            decide
          · change p 8 = true ↔ (8 : ℕ) ≤ 3
            rw [h8]
            decide
          · change p 9 = true ↔ (9 : ℕ) ≤ 3
            rw [h9]
            decide
          · change p 10 = true ↔ (10 : ℕ) ≤ 3
            rw [h10]
            decide
          · change p 11 = true ↔ (11 : ℕ) ≤ 3
            rw [h11]
            decide
      · have h3f : p 3 = false := Bool.eq_false_of_not_eq_true h3
        have h4f : p 4 = false := by
          by_contra hn
          exact hgap 2 2 (by decide) h2 h3f (Bool.eq_true_of_not_eq_false hn)
        have h5f : p 5 = false := by
          by_contra hn
          exact hgap 2 3 (by decide) h2 h3f (Bool.eq_true_of_not_eq_false hn)
        have h6f : p 6 = false := by
          by_contra hn
          exact hgap 2 4 (by decide) h2 h3f (Bool.eq_true_of_not_eq_false hn)
        refine ⟨2, by decide, ?_⟩
        intro i
        fin_cases i
        · change p 0 = true ↔ (0 : ℕ) ≤ 2
          rw [h0]
          decide
        · change p 1 = true ↔ (1 : ℕ) ≤ 2
          rw [h1]
          decide
        · change p 2 = true ↔ (2 : ℕ) ≤ 2
          rw [h2]
          decide
        · change p 3 = true ↔ (3 : ℕ) ≤ 2
          rw [h3f]
          decide
        · change p 4 = true ↔ (4 : ℕ) ≤ 2
          rw [h4f]
          decide
        · change p 5 = true ↔ (5 : ℕ) ≤ 2
          rw [h5f]
          decide
        · change p 6 = true ↔ (6 : ℕ) ≤ 2
          rw [h6f]
          decide
        · change p 7 = true ↔ (7 : ℕ) ≤ 2
          rw [h7]
          decide
        · change p 8 = true ↔ (8 : ℕ) ≤ 2
          rw [h8]
          decide
        · change p 9 = true ↔ (9 : ℕ) ≤ 2
          rw [h9]
          decide
        · change p 10 = true ↔ (10 : ℕ) ≤ 2
          rw [h10]
          decide
        · change p 11 = true ↔ (11 : ℕ) ≤ 2
          rw [h11]
          decide
    · have h2f : p 2 = false := Bool.eq_false_of_not_eq_true h2
      have h3f : p 3 = false := by
        by_contra hn
        exact hgap 1 2 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
      have h4f : p 4 = false := by
        by_contra hn
        exact hgap 1 3 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
      have h5f : p 5 = false := by
        by_contra hn
        exact hgap 1 4 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
      have h6f : p 6 = false := by
        by_contra hn
        exact hgap 1 5 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
      refine ⟨1, by decide, ?_⟩
      intro i
      fin_cases i
      · change p 0 = true ↔ (0 : ℕ) ≤ 1
        rw [h0]
        decide
      · change p 1 = true ↔ (1 : ℕ) ≤ 1
        rw [h1]
        decide
      · change p 2 = true ↔ (2 : ℕ) ≤ 1
        rw [h2f]
        decide
      · change p 3 = true ↔ (3 : ℕ) ≤ 1
        rw [h3f]
        decide
      · change p 4 = true ↔ (4 : ℕ) ≤ 1
        rw [h4f]
        decide
      · change p 5 = true ↔ (5 : ℕ) ≤ 1
        rw [h5f]
        decide
      · change p 6 = true ↔ (6 : ℕ) ≤ 1
        rw [h6f]
        decide
      · change p 7 = true ↔ (7 : ℕ) ≤ 1
        rw [h7]
        decide
      · change p 8 = true ↔ (8 : ℕ) ≤ 1
        rw [h8]
        decide
      · change p 9 = true ↔ (9 : ℕ) ≤ 1
        rw [h9]
        decide
      · change p 10 = true ↔ (10 : ℕ) ≤ 1
        rw [h10]
        decide
      · change p 11 = true ↔ (11 : ℕ) ≤ 1
        rw [h11]
        decide

  have CI_interval_of_no_short_gap (p : Fin 12 → Bool)
      (hlocal : ∀ i, p i = true → p (i+1) = true ∨ p (i+11) = true)
      (hsome : ∃ i, p i = true) (hmissing : ∃ i, p i = false)
      (hgap : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
        p i = true → p (i+1) = false → p (i+(k.val : Fin 12)) = true → False) :
      CI_IntervalPattern p := by
    obtain ⟨s, hs, hprev⟩ := CI_exists_boundary p hsome hmissing
    let q : Fin 12 → Bool := fun i => p (i+s)
    have hq0 : q 0 = true := by simpa [q] using hs
    have hq11 : q 11 = false := by simpa [q,add_comm] using hprev
    have hqlocal : ∀ i, q i = true → q (i+1) = true ∨ q (i+11) = true := by
      intro i hi
      simpa only [q,add_assoc,add_comm,add_left_comm] using hlocal (i+s) hi
    have hqgap : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
        q i = true → q (i+1) = false → q (i+(k.val : Fin 12)) = true → False := by
      intro i k hk hi hn he
      apply hgap (i+s) k hk hi
      · simpa only [q,add_assoc,add_comm,add_left_comm] using hn
      · simpa only [q,add_assoc,add_comm,add_left_comm] using he
    obtain ⟨l, hl, hpat⟩ := CI_normalized_interval q hq0 hq11 hqlocal hqgap
    refine ⟨s,l,hl,?_⟩
    intro i
    simpa only [q,sub_add_cancel] using hpat (i-s)


  have CI_forward_path : ∀ i : Fin 12, ∀ k : Fin 6,
      (CI_forward i k.val).IsPath := by
    have h : ∀ i : Fin 12, ∀ k : Fin 6, (CI_forward i k.val).support.Nodup := by decide
    exact fun i k => (Walk.isPath_def _).mpr (h i k)

  have CI_forward_first : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
      (CI_forward i k.val).getVert 1 = i+1 := by decide

  /- A dodecagon cannot make an excursion of at most five edges between
  vertices of another shortest dodecagon. -/
  have CI_no_short_gap {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
      (C D : (cycleGraph 12).Copy G) (i : Fin 12) (k : Fin 6)
      (hk : 2 ≤ k.val) (hi : C i ∈ Set.range D)
      (hnext : C (i+1) ∉ Set.range D)
      (hend : C (i+(k.val : Fin 12)) ∈ Set.range D) : False := by
    classical
    let p := (CI_forward i k.val).map C.toHom
    have hp : p.IsPath := (CI_forward_path i k).map C.injective
    obtain ⟨q, hqLen, hqSupport⟩ := CI_exists_short_walk D hi hend
    have hlen : p.length = k.val := by simp [p, CI_forward_length]
    have he : p = q.bypass := CI_paths_eq_of_add_lt_girth hmin hp q.bypass_isPath (by
      have hb := q.length_bypass_le_length
      have hklt := k.isLt
      omega)
    have hv : p.getVert 1 ∈ Set.range D := by
      rw [he]
      exact hqSupport _ (q.support_bypass_subset_support (q.bypass.getVert_mem_support 1))
    have hf : p.getVert 1 = C (i+1) := by
      simp only [p, Walk.getVert_map, CI_forward_first i k hk]
      rfl
    exact hnext (hf ▸ hv)

  /- Any two distinct meeting shortest C12 supports in a graph of maximum
  degree three intersect in one cyclic interval of 1--6 edges. -/
  have CI_intersection_interval {V : Type} [Fintype V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v ≤ 3)
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
      (C D : (cycleGraph 12).Copy G) (hne : Set.range C ≠ Set.range D)
      (hmeet : ∃ i, C i ∈ Set.range D) :
      ∃ s : Fin 12, ∃ l : Fin 7, 1 ≤ l.val ∧ ∀ i : Fin 12,
        C i ∈ Set.range D ↔ (i-s).val ≤ l.val := by
    classical
    let p : Fin 12 → Bool := fun i => decide (C i ∈ Set.range D)
    have hlocal : ∀ i, p i = true → p (i+1) = true ∨ p (i+11) = true := by
      intro i hi
      simpa only [p, decide_eq_true_eq] using
        CI_common_vertex_has_common_neighbor hdeg C D i (of_decide_eq_true hi)
    have hsome : ∃ i, p i = true := by
      obtain ⟨i, hi⟩ := hmeet
      exact ⟨i, by simpa only [p, decide_eq_true_eq] using hi⟩
    have hmissing : ∃ i, p i = false := by
      by_contra hn
      push Not at hn
      have hsub : Set.range C ⊆ Set.range D := by
        rintro _ ⟨i, rfl⟩
        have ht : p i = true := Bool.eq_true_of_not_eq_false (hn i)
        exact of_decide_eq_true ht
      apply hne
      apply Set.eq_of_subset_of_ncard_le hsub
      have hc : (Set.range C).ncard = 12 := by
        simpa using Set.ncard_range_of_injective C.injective
      have hd : (Set.range D).ncard = 12 := by
        simpa using Set.ncard_range_of_injective D.injective
      omega
    have hinterval : CI_IntervalPattern p := CI_interval_of_no_short_gap p hlocal hsome hmissing (by
      intro i k hk hi hn he
      exact CI_no_short_gap hmin C D i k hk
        (of_decide_eq_true hi) (of_decide_eq_false hn) (of_decide_eq_true he))
    obtain ⟨s, l, hl, hpat⟩ := hinterval
    exact ⟨s, l, hl, fun i => by simpa only [p, decide_eq_true_eq] using hpat i⟩

  /- A clean four-edge overlap of two dodecagons gives a C16.
  The circular-list constructor is reused from the checked ring-lift proof.
  This file assumes the displayed clean overlap explicitly; it does not assert
  that arbitrary shortest cycles have that intersection. -/


  /- An injective circular adjacency list gives a cycle copy with exactly that vertex range. -/
  have FO_cycle_of_circular_list {V : Type} (G : SimpleGraph V) (l : List V)
      (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
      (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) :
      ∃ C : (cycleGraph l.length).Copy G, ∀ v, v ∈ Set.range C ↔ v ∈ l := by
    let : NeZero l.length := ⟨by omega⟩
    have pos : 1 < l.length := by omega
    have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i + 1)) := by
      have val : (i + 1 : Fin l.length).val = (i.val + 1) % l.length := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
      by_cases inside : i.val + 1 < l.length
      · have eq : (i + 1 : Fin l.length).val = i.val + 1 := val.trans (Nat.mod_eq_of_lt inside)
        simpa only [List.get_eq_getElem, eq] using path.getElem i.val inside
      · have last : i.val = l.length - 1 := by omega
        have start : (i + 1 : Fin l.length).val = 0 := by
          rw [val, show i.val + 1 = l.length by omega, Nat.mod_self]
        have h := close (List.length_pos_iff.mp (by omega))
        simpa only [List.get_eq_getElem, last, start, List.head_eq_getElem,
          List.getLast_eq_getElem] using h
    have map : ∀ i j : Fin l.length, (cycleGraph l.length).Adj i j → G.Adj (l.get i) (l.get j) := by
      intro i j adj
      have diff : i - j = 1 ∨ j - i = 1 := by
        simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
      rcases diff with h | h
      · have eq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
        simpa only [eq] using (next j).symm
      · have eq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
        simpa only [eq] using next i
    refine ⟨⟨⟨l.get, fun {i j} h => map i j h⟩, distinct.injective_get⟩, ?_⟩
    intro v
    change (∃ i : Fin l.length, l.get i = v) ↔ v ∈ l
    exact List.mem_iff_get.symm


  /- Two C12 copies agreeing on positions 0--4, with precisely these common
  vertices, have an actual C16 formed by their two complementary arcs. -/
  have FO_cycle16_of_clean_four_overlap {V : Type} {G : SimpleGraph V}
      (C D : (cycleGraph 12).Copy G)
      (heq : ∀ i : Fin 12, i.val ≤ 4 → C i = D i)
      (hcommon : ∀ i : Fin 12, C i ∈ Set.range D → i.val ≤ 4) :
      cycleGraph 16 ⊑ G := by
    have hDoutside : ∀ j : Fin 12, 4 < j.val → D j ∉ Set.range C := by
      intro j hj hmem
      obtain ⟨i, hi⟩ := hmem
      have hi4 := hcommon i ⟨j, hi.symm⟩
      have hij : i = j := D.injective ((heq i hi4).symm.trans hi)
      subst j
      omega
    let A : List (Fin 12) := [4,5,6,7,8,9,10,11,0]
    let B : List (Fin 12) := [11,10,9,8,7,6,5]
    let l : List V := A.map C ++ B.map D
    have hA : A.Nodup := by decide
    have hB : B.Nodup := by decide
    have hdis : List.Disjoint (A.map C) (B.map D) := by
      apply List.disjoint_left.mpr
      intro v hvA hvB
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hvA
      obtain ⟨j, hj, he⟩ := List.mem_map.mp hvB
      exact hDoutside j (by
        have hb : ∀ j ∈ B, 4 < j.val := by decide
        exact hb j hj) ⟨i, he.symm⟩
    have hnodup : l.Nodup := List.nodup_append.mpr
      ⟨hA.map C.injective, hB.map D.injective, by
        intro a ha b hb he
        subst b
        exact List.disjoint_left.mp hdis ha hb⟩
    have hlen : l.length = 16 := by simp [l,A,B]
    have hpath : l.IsChain G.Adj := by
      dsimp only [l,A,B]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.isChain_cons_cons, List.IsChain.singleton, and_true]
      exact ⟨C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 4 5),
        C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 5 6),
        C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 6 7),
        C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 7 8),
        C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 8 9),
        C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 9 10),
        C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 10 11),
        C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 11 0),
        by rw [heq 0 (by decide)]; exact D.toHom.map_rel' (by decide),
        D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 11 10),
        D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 10 9),
        D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 9 8),
        D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 8 7),
        D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 7 6),
        D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 6 5)⟩
    have hclose (h : l ≠ []) : G.Adj (l.getLast h) (l.head h) := by
      change G.Adj (D 5) (C 4)
      rw [heq 4 (by decide)]
      exact D.toHom.map_rel' (by decide)
    obtain ⟨E, _⟩ := FO_cycle_of_circular_list G l (by omega) hnodup hpath hclose
    rw [hlen] at E
    exact ⟨E⟩

  /- The no-C16 hypothesis rules out a maximal clean overlap of four edges. -/
  have FO_not_clean_four_overlap {V : Type} {G : SimpleGraph V}
      (h16 : ¬ cycleGraph 16 ⊑ G) (C D : (cycleGraph 12).Copy G)
      (heq : ∀ i : Fin 12, i.val ≤ 4 → C i = D i)
      (hcommon : ∀ i : Fin 12, C i ∈ Set.range D → i.val ≤ 4) : False :=
    h16 (FO_cycle16_of_clean_four_overlap C D heq hcommon)

  /- Repeated two-edge overlap of shortest dodecagons, displayed as a clean
  aligned theta patch. No vertex-transitivity or UniqueTwo premise is used.
  The arc and reparametrization helpers reuse the checked round-four arguments.
  -/


  have DT_step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide

  let DT_forward (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s + (d : Fin 12)) :=
    Nat.rec (motive := fun d => (cycleGraph 12).Walk s (s + (d : Fin 12)))
      (Walk.nil.copy rfl (by simp))
      (fun d p => p.concat (by simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_assoc] using (show ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) from by decide) (s + (d : Fin 12))))

  have DT_forward_length (s : Fin 12) (d : Nat) : (DT_forward s d).length = d := by
    induction d with
    | zero => simp [DT_forward]
    | succ d ih => simp [DT_forward, ih]

  have DT_arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
  have DT_short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide

  have DT_exists_short_base_walk (i j : Fin 12) :
      ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
    rcases DT_short_direction i j with hf | hr
    · exact ⟨(DT_forward i (j - i).val).copy rfl (DT_arc_ends i j), by simpa [DT_forward_length] using hf⟩
    · exact ⟨((DT_forward j (i - j).val).copy rfl (DT_arc_ends j i)).reverse, by simpa [DT_forward_length] using hr⟩

  /- Every two vertices on a dodecagon admit a walk of at most six edges
  which remains inside that dodecagon. -/
  have DT_exists_short_walk {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
      {x y : V} (hx : x ∈ Set.range c) (hy : y ∈ Set.range c) :
      ∃ p : G.Walk x y, p.length ≤ 6 ∧ ∀ v ∈ p.support, v ∈ Set.range c := by
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    obtain ⟨p, hp⟩ := DT_exists_short_base_walk i j
    refine ⟨p.map c.toHom, by simpa [DT_forward_length] using hp, ?_⟩
    intro v hv
    simp only [Walk.support_map, List.mem_map] at hv
    obtain ⟨k, _, rfl⟩ := hv
    exact ⟨k, rfl⟩

  /- A detour avoiding an edge gives a cycle through that edge, without adding
  vertices or increasing the detour length. -/
  have DT_cycle_through_edge_of_detour {V : Type} {G : SimpleGraph V}
      {x y : V} (hxy : G.Adj x y) (p : G.Walk y x)
      (havoid : s(x,y) ∉ p.edges) :
      ∃ q : G.Walk x x, q.IsCycle ∧ q.length ≤ p.length + 1 ∧
        s(x,y) ∈ q.edges ∧ (∀ v ∈ q.support, v ∈ x :: p.support) := by
    classical
    let q : G.Walk x x := p.bypass.cons hxy
    have hq : q.IsCycle := (Walk.cons_isCycle_iff _ _).mpr
      ⟨p.bypass_isPath, fun he => havoid (p.edges_bypass_subset_edges he)⟩
    refine ⟨q, hq, ?_, ?_, ?_⟩
    · change p.bypass.length + 1 ≤ p.length + 1
      exact Nat.add_le_add_right p.length_bypass_le_length 1
    · simp [q]
    · intro v hv
      simp only [q, Walk.support_cons, List.mem_cons] at hv ⊢
      rcases hv with hv | hv
      · exact Or.inl hv
      · exact Or.inr (p.support_bypass_subset_support hv)


  /- A shortest dodecagon has no chord. -/
  have DT_copy_adj_iff {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (c : (cycleGraph 12).Copy G) (i j : Fin 12) :
      G.Adj (c i) (c j) ↔ (cycleGraph 12).Adj i j := by
    constructor
    · intro hij
      by_contra hn
      obtain ⟨p, hpLen⟩ := DT_exists_short_base_walk j i
      have havoid : s(c i,c j) ∉ (p.map c.toHom).edges := by
        intro he
        rw [Walk.edges_map] at he
        obtain ⟨e, he, hmap⟩ := List.mem_map.mp he
        have heq : e = s(i,j) := Sym2.map.injective c.injective hmap
        subst e
        exact hn (p.adj_of_mem_edges he)
      obtain ⟨q, hq, hqLen, _, _⟩ :=
        DT_cycle_through_edge_of_detour hij (p.map c.toHom) havoid
      have hlo := hmin _ q hq
      simp only [Walk.length_map] at hqLen
      omega
    · exact c.toHom.map_rel'

  let DT_reindex (i : Fin 12) (flip : Bool) (j : Fin 12) : Fin 12 :=
    if flip then i - j else i + j

  have DT_reindex_inj : ∀ i flip, Function.Injective (DT_reindex i flip) := by decide
  have DT_reindex_surj : ∀ i flip, Function.Surjective (DT_reindex i flip) := by decide
  have DT_reindex_adj : ∀ i flip j k,
      (cycleGraph 12).Adj j k → (cycleGraph 12).Adj (DT_reindex i flip j) (DT_reindex i flip k) := by decide

  let DT_reparam {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
      (i : Fin 12) (flip : Bool) : (cycleGraph 12).Copy G := {
    toHom := {
      toFun := fun j => c (DT_reindex i flip j)
      map_rel' := fun {_ _} h => c.toHom.map_rel' (DT_reindex_adj i flip _ _ h)
    }
    injective' := c.injective.comp (DT_reindex_inj i flip)
  }

  have DT_range_reparam {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
      (i : Fin 12) (flip : Bool) : Set.range (DT_reparam c i flip) = Set.range c := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨DT_reindex i flip j, rfl⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := DT_reindex_surj i flip j
      exact ⟨k, congrArg c hk⟩


  have DT_align_edge {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
      (D : (cycleGraph 12).Copy G) {x y : V}
      (hx : x ∈ Set.range D) (hy : y ∈ Set.range D) (hxy : G.Adj x y) :
      ∃ B : (cycleGraph 12).Copy G, B 0 = x ∧ B 1 = y ∧ Set.range B = Set.range D := by
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    have hij : (cycleGraph 12).Adj i j := (DT_copy_adj_iff hmin D i j).mp (by simpa [hi,hj] using hxy)
    have ha : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → j = i+1 ∨ j = i+11 := by decide
    rcases ha i j hij with rfl | rfl
    · refine ⟨DT_reparam D i false, ?_, ?_, DT_range_reparam _ _ _⟩
      · simpa [DT_reparam,DT_reindex] using hi
      · simpa [DT_reparam,DT_reindex] using hj
    · refine ⟨DT_reparam D i true, ?_, ?_, DT_range_reparam _ _ _⟩
      · simpa [DT_reparam,DT_reindex] using hi
      · have he : ∀ i : Fin 12, i-1 = i+11 := by decide
        simpa [DT_reparam,DT_reindex,he] using hj

  have DT_alignment_step {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
      (A B : (cycleGraph 12).Copy G) (i : Fin 12)
      (h0 : A i = B i) (h1 : A (i+1) = B (i+1))
      (h2 : A (i+2) ∈ Set.range B) : A (i+2) = B (i+2) := by
    obtain ⟨j, hj⟩ := h2
    have hadj : (cycleGraph 12).Adj (i+1) j := (DT_copy_adj_iff hmin B _ _).mp (by
      rw [← h1,hj]
      exact A.toHom.map_rel' (by
        have he : ∀ i : Fin 12, (cycleGraph 12).Adj (i+1) (i+2) := by decide
        exact he i))
    have ha : ∀ i j : Fin 12, (cycleGraph 12).Adj (i+1) j → j=i ∨ j=i+2 := by decide
    rcases ha i j hadj with hji | hji
    · subst j
      have he := A.injective (h0.trans hj)
      have hn : ∀ i : Fin 12, i ≠ i+2 := by decide
      exact False.elim (hn i he)
    · simpa only [hji] using hj.symm

  /- Reparametrize an interval overlap so both displayed cycles agree exactly
  on indices 0 through l, and have no other common vertices. -/
  have DT_align_interval {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
      (C D : (cycleGraph 12).Copy G) (s : Fin 12) (l : Fin 7) (hl : 1 ≤ l.val)
      (hpat : ∀ i : Fin 12, C i ∈ Set.range D ↔ (i-s).val ≤ l.val) :
      ∃ A B : (cycleGraph 12).Copy G,
        Set.range A = Set.range C ∧ Set.range B = Set.range D ∧
        (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l.val) ∧
        (∀ i : Fin 12, i.val ≤ l.val → A i = B i) := by
    let A := DT_reparam C s false
    have hAR : Set.range A = Set.range C := DT_range_reparam C s false
    have hmem : ∀ i : Fin 12, A i ∈ Set.range D ↔ i.val ≤ l.val := by
      intro i
      change C (s+i) ∈ Set.range D ↔ i.val ≤ l.val
      rw [hpat]
      have he : s+i-s = i := by abel
      rw [he]
    obtain ⟨B,hB0,hB1,hBR⟩ := DT_align_edge hmin D ((hmem 0).mpr (by omega))
      ((hmem 1).mpr (by simpa using hl)) (A.toHom.map_rel' (by decide))
    have hm : ∀ i : Fin 12, i.val ≤ l.val → A i ∈ Set.range B := by
      intro i hi
      rw [hBR]
      exact (hmem i).mpr hi
    have h0 : A 0 = B 0 := hB0.symm
    have h1 : A 1 = B 1 := hB1.symm
    have h2 (h : 2 ≤ l.val) : A 2 = B 2 :=
      DT_alignment_step hmin A B 0 h0 h1 (hm 2 (by simpa using h))
    have h3 (h : 3 ≤ l.val) : A 3 = B 3 :=
      DT_alignment_step hmin A B 1 h1 (h2 (by omega)) (hm 3 (by simpa using h))
    have h4 (h : 4 ≤ l.val) : A 4 = B 4 :=
      DT_alignment_step hmin A B 2 (h2 (by omega)) (h3 (by omega)) (hm 4 (by simpa using h))
    have h5 (h : 5 ≤ l.val) : A 5 = B 5 :=
      DT_alignment_step hmin A B 3 (h3 (by omega)) (h4 (by omega)) (hm 5 (by simpa using h))
    have h6 (h : 6 ≤ l.val) : A 6 = B 6 :=
      DT_alignment_step hmin A B 4 (h4 (by omega)) (h5 (by omega)) (hm 6 (by simpa using h))
    refine ⟨A,B,hAR,hBR,?_,?_⟩
    · intro i
      rw [hBR]
      exact hmem i
    · intro i hi
      fin_cases i
      · exact h0
      · exact h1
      · exact h2 hi
      · exact h3 hi
      · exact h4 hi
      · exact h5 hi
      · exact h6 hi
      · change 7 ≤ l.val at hi
        have hlt := l.isLt
        omega
      · change 8 ≤ l.val at hi
        have hlt := l.isLt
        omega
      · change 9 ≤ l.val at hi
        have hlt := l.isLt
        omega
      · change 10 ≤ l.val at hi
        have hlt := l.isLt
        omega
      · change 11 ≤ l.val at hi
        have hlt := l.isLt
        omega

  /- The explicit data of a clean theta formed by two shortest dodecagons.
  The shared arm has l edges; the other two arms have 12-l edges each. -/
  let DT_CleanTheta {V : Type} (G : SimpleGraph V) (l : ℕ) : Prop :=
    ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
      (∀ i : Fin 12, i.val ≤ l → A i = B i)

  /- A repeated ordered two-edge path in distinct shortest C12 supports
  forces one of the four clean theta overlap lengths 2, 3, 5, 6. -/
  have DT_clean_theta_of_shared_two_path {V : Type} [Fintype V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v ≤ 3)
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
      (h16 : ¬ cycleGraph 16 ⊑ G)
      (C D : (cycleGraph 12).Copy G) (hne : Set.range C ≠ Set.range D)
      (h0 : C 0 = D 0) (h1 : C 1 = D 1) (h2 : C 2 = D 2) :
      ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5 ∨ l=6) ∧ DT_CleanTheta G l := by
    obtain ⟨s,l,hl,hpat⟩ := CI_intersection_interval hdeg hmin C D hne ⟨0,0,h0.symm⟩
    have hsmall : ∀ s : Fin 12, ∀ l : Fin 7,
        (0-s).val ≤ l.val → (1-s).val ≤ l.val → (2-s).val ≤ l.val → 2 ≤ l.val := by decide
    have hl2 : 2 ≤ l.val := hsmall s l
      ((hpat 0).mp ⟨0,h0.symm⟩) ((hpat 1).mp ⟨1,h1.symm⟩) ((hpat 2).mp ⟨2,h2.symm⟩)
    obtain ⟨A,B,_,_,hmem,heq⟩ := DT_align_interval hmin C D s l hl hpat
    have hn4 : l.val ≠ 4 := by
      intro he
      apply h16
      exact FO_cycle16_of_clean_four_overlap A B
        (fun i hi => heq i (by omega)) (fun i hi => by have h := (hmem i).mp hi; omega)
    refine ⟨l.val,?_,A,B,hmem,heq⟩
    have hlt := l.isLt
    omega

  /- Failure of ordered two-path uniqueness supplies the same clean theta data. -/
  have DT_clean_theta_of_not_unique_two {V : Type} [Fintype V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v ≤ 3)
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
      (h16 : ¬ cycleGraph 16 ⊑ G)
      (hfail : ¬ ∀ C D : (cycleGraph 12).Copy G,
        C 0 = D 0 → C 1 = D 1 → C 2 = D 2 → Set.range C = Set.range D) :
      ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5 ∨ l=6) ∧ DT_CleanTheta G l := by
    classical
    push Not at hfail
    obtain ⟨C,D,h0,h1,h2,hne⟩ := hfail
    exact DT_clean_theta_of_shared_two_path hdeg hmin h16 C D hne h0 h1 h2


  have DT_cycle_length_ge_twelve {V : Type} {G : SimpleGraph V}
      (hbip : G.IsBipartite) (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
      (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G) :
      ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length := by
    intro v q hq
    have h3 := hq.three_le_length
    obtain ⟨n, hn⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
    by_contra hlt
    have hcases : q.length=4 ∨ q.length=6 ∨ q.length=8 ∨ q.length=10 := by omega
    rcases hcases with hL | hL | hL | hL
    · exact h4 ((cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨v,q,hq,hL⟩)
    · exact h6 ((cycleGraph_isContained_iff (by decide : 2 < 6)).mpr ⟨v,q,hq,hL⟩)
    · exact h8 ((cycleGraph_isContained_iff (by decide : 2 < 8)).mpr ⟨v,q,hq,hL⟩)
    · exact h10 ((cycleGraph_isContained_iff (by decide : 2 < 10)).mpr ⟨v,q,hq,hL⟩)

  /- The clean theta alternatives from the actual girth-twelve parent premises.
  Connectedness, vertex transitivity, order bounds, and a triple are unnecessary
  for this structural extraction. -/
  have DT_clean_theta_of_forbidden_not_unique_two {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3) (hbip : G.IsBipartite)
      (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
      (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
      (h16 : ¬ cycleGraph 16 ⊑ G)
      (hfail : ¬ ∀ C D : (cycleGraph 12).Copy G,
        C 0 = D 0 → C 1 = D 1 → C 2 = D 2 → Set.range C = Set.range D) :
      ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5 ∨ l=6) ∧ DT_CleanTheta G l :=
    DT_clean_theta_of_not_unique_two (fun v => Nat.le_of_eq (hdeg v))
      (DT_cycle_length_ge_twelve hbip h4 h6 h8 h10) h16 hfail

  /- The same extraction with the clean theta displayed directly in the type. -/
  have DT_theta_data_of_forbidden_not_unique_two {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3) (hbip : G.IsBipartite)
      (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
      (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
      (h16 : ¬ cycleGraph 16 ⊑ G)
      (hfail : ¬ ∀ C D : (cycleGraph 12).Copy G,
        C 0 = D 0 → C 1 = D 1 → C 2 = D 2 → Set.range C = Set.range D) :
      ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5 ∨ l=6) ∧
        ∃ A B : (cycleGraph 12).Copy G,
          (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
          (∀ i : Fin 12, i.val ≤ l → A i = B i) := by
    simpa only [DT_CleanTheta] using DT_clean_theta_of_forbidden_not_unique_two G
      hdeg hbip h4 h6 h8 h10 h16 hfail


  /- Every ordered two-edge path lies on a C12 in a finite cubic
  vertex-transitive graph containing a clean theta with three six-edge arms.
  No girth or forbidden-cycle premise is needed once the theta is displayed.
  -/


  /- An injective circular adjacency list gives a cycle copy with exactly that vertex range. -/
  have SC_cycle_of_circular_list_indexed {V : Type} (G : SimpleGraph V) (l : List V)
      (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
      (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) :
      ∃ C : (cycleGraph l.length).Copy G, ∀ i, C i = l.get i := by
    let : NeZero l.length := ⟨by omega⟩
    have pos : 1 < l.length := by omega
    have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i + 1)) := by
      have val : (i + 1 : Fin l.length).val = (i.val + 1) % l.length := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
      by_cases inside : i.val + 1 < l.length
      · have eq : (i + 1 : Fin l.length).val = i.val + 1 := val.trans (Nat.mod_eq_of_lt inside)
        simpa only [List.get_eq_getElem, eq] using path.getElem i.val inside
      · have last : i.val = l.length - 1 := by omega
        have start : (i + 1 : Fin l.length).val = 0 := by
          rw [val, show i.val + 1 = l.length by omega, Nat.mod_self]
        have h := close (List.length_pos_iff.mp (by omega))
        simpa only [List.get_eq_getElem, last, start, List.head_eq_getElem,
          List.getLast_eq_getElem] using h
    have map : ∀ i j : Fin l.length, (cycleGraph l.length).Adj i j → G.Adj (l.get i) (l.get j) := by
      intro i j adj
      have diff : i - j = 1 ∨ j - i = 1 := by
        simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
      rcases diff with h | h
      · have eq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
        simpa only [eq] using (next j).symm
      · have eq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
        simpa only [eq] using next i
    exact ⟨⟨⟨l.get, fun {i j} h => map i j h⟩, distinct.injective_get⟩, fun _ => rfl⟩


  /- The two complementary six-edge arms form the third displayed C12. -/
  have SC_third_cycle_coordinates {V : Type} {G : SimpleGraph V}
      (A B : (cycleGraph 12).Copy G)
      (hmem : ∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ 6)
      (heq : ∀ i : Fin 12, i.val ≤ 6 → A i = B i) :
      ∃ T : (cycleGraph 12).Copy G, ∀ i : Fin 12,
        T i = if i.val ≤ 6 then A (0-i) else B i := by
    have hBoutside : ∀ j : Fin 12, 6 < j.val → B j ∉ Set.range A := by
      intro j hj hmemB
      obtain ⟨i, hi⟩ := hmemB
      have hi6 := (hmem i).mp ⟨j,hi.symm⟩
      have hij : i=j := B.injective ((heq i hi6).symm.trans hi)
      subst j
      omega
    let X : List (Fin 12) := [0,11,10,9,8,7,6]
    let Y : List (Fin 12) := [7,8,9,10,11]
    let l : List V := X.map A ++ Y.map B
    have hX : X.Nodup := by decide
    have hY : Y.Nodup := by decide
    have hnodup : l.Nodup := List.nodup_append.mpr ⟨hX.map A.injective,hY.map B.injective,by
      intro a ha b hb he
      obtain ⟨i,_,hi⟩ := List.mem_map.mp ha
      obtain ⟨j,hj,hbj⟩ := List.mem_map.mp hb
      apply hBoutside j (by
        have hY : ∀ j ∈ Y, 6 < j.val := by decide
        exact hY j hj)
      exact ⟨i,hi.trans (he.trans hbj.symm)⟩⟩
    have hlen : l.length = 12 := by simp [l,X,Y]
    have hpath : l.IsChain G.Adj := by
      dsimp only [l,X,Y]
      simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.IsChain.singleton,and_true]
      exact ⟨A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 0 11),
        A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 11 10),
        A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 10 9),
        A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 9 8),
        A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 8 7),
        A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 7 6),
        by rw [heq 6 (by decide)]; exact B.toHom.map_rel' (by decide),
        B.toHom.map_rel' (by decide : (cycleGraph 12).Adj 7 8),
        B.toHom.map_rel' (by decide : (cycleGraph 12).Adj 8 9),
        B.toHom.map_rel' (by decide : (cycleGraph 12).Adj 9 10),
        B.toHom.map_rel' (by decide : (cycleGraph 12).Adj 10 11)⟩
    have hclose (h : l ≠ []) : G.Adj (l.getLast h) (l.head h) := by
      change G.Adj (B 11) (A 0)
      rw [heq 0 (by decide)]
      exact B.toHom.map_rel' (by decide)
    letI : NeZero l.length := ⟨by omega⟩
    obtain ⟨T,hget⟩ := SC_cycle_of_circular_list_indexed G l (by omega) hnodup hpath hclose
    refine ⟨T,?_⟩
    intro i
    fin_cases i <;> simp [l,X,Y] at hget ⊢ <;> exact hget _

  /- The third cycle with its branch-neighbor positions displayed. -/
  have SC_third_cycle {V : Type} {G : SimpleGraph V}
      (A B : (cycleGraph 12).Copy G)
      (hmem : ∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ 6)
      (heq : ∀ i : Fin 12, i.val ≤ 6 → A i = B i) :
      ∃ T : (cycleGraph 12).Copy G, T 0 = A 0 ∧ T 1 = A 11 ∧ T 11 = B 11 := by
    obtain ⟨T,hT⟩ := SC_third_cycle_coordinates A B hmem heq
    refine ⟨T,?_,?_,?_⟩
    · simpa using hT 0
    · have h := hT 1
      have hi : (0-(1 : Fin 12)) = 11 := by decide
      rw [if_pos (by decide),hi] at h
      exact h
    · simpa using hT 11

  /- A clean six-arm theta gives all ordered neighbor-pair types at a branch vertex. -/
  have SC_two_path_coverage_at_branch {V : Type} [Fintype V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (A B : (cycleGraph 12).Copy G)
      (hmem : ∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ 6)
      (heq : ∀ i : Fin 12, i.val ≤ 6 → A i = B i) :
      ∀ u w, G.Adj u (A 0) → G.Adj (A 0) w → u ≠ w →
        ∃ C : (cycleGraph 12).Copy G, C 0=u ∧ C 1=A 0 ∧ C 2=w := by
    classical
    obtain ⟨T,hT0,hT1,hT11⟩ := SC_third_cycle A B hmem heq
    have hA : A 1 ≠ A 11 := fun h => by have h' := A.injective h; exact (by decide : (1 : Fin 12) ≠ 11) h'
    have hB : A 1 ≠ B 11 := by
      rw [heq 1 (by decide)]
      exact fun h => (by decide : (1 : Fin 12) ≠ 11) (B.injective h)
    have hAB : A 11 ≠ B 11 := by
      intro h
      have hcommon := (hmem 11).mp ⟨11,h.symm⟩
      omega
    have hN : G.neighborFinset (A 0) = {A 1,A 11,B 11} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr (A.toHom.map_rel' (by decide))
        · exact (G.mem_neighborFinset _ _).mpr (A.toHom.map_rel' (by decide))
        · rw [heq 0 (by decide)]
          exact (G.mem_neighborFinset _ _).mpr (B.toHom.map_rel' (by decide))
      · have hc : ({A 1,A 11,B 11} : Finset V).card = 3 := by simp [hA,hB,hAB]
        rw [hc]
        change G.degree (A 0) ≤ 3
        exact (hdeg (A 0)).le
    intro u w hu hw hne
    have hu' : u=A 1 ∨ u=A 11 ∨ u=B 11 := by
      have h := (G.mem_neighborFinset _ _).mpr hu.symm
      rw [hN] at h
      simpa only [Finset.mem_insert,Finset.mem_singleton] using h
    have hw' : w=A 1 ∨ w=A 11 ∨ w=B 11 := by
      have h := (G.mem_neighborFinset _ _).mpr hw
      rw [hN] at h
      simpa only [Finset.mem_insert,Finset.mem_singleton] using h
    rcases hu' with rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · exact ⟨DT_reparam A 1 true, by rfl, by rfl, by rfl⟩
    · refine ⟨DT_reparam B 1 true,?_,?_,?_⟩
      · exact (heq 1 (by decide)).symm
      · exact (heq 0 (by decide)).symm
      · rfl
    · exact ⟨DT_reparam A 11 false, by rfl, by rfl, by rfl⟩
    · exact False.elim (hne rfl)
    · exact ⟨DT_reparam T 1 true,hT1,hT0,hT11⟩
    · refine ⟨DT_reparam B 11 false,?_,?_,?_⟩
      · rfl
      · exact (heq 0 (by decide)).symm
      · exact (heq 1 (by decide)).symm
    · exact ⟨DT_reparam T 11 false,hT11,hT0,hT1⟩
    · exact False.elim (hne rfl)

  /- CleanTheta6 in a finite cubic vertex-transitive graph implies that every
  ordered nonbacktracking two-edge path extends to a displayed C12. -/
  have SC_all_two_paths_of_clean_theta_six {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
      (htheta : DT_CleanTheta G 6) :
      ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
        ∃ C : (cycleGraph 12).Copy G, C 0=u ∧ C 1=v ∧ C 2=w := by
    obtain ⟨A,B,hmem,heq⟩ := htheta
    intro u v w huv hvw hne
    obtain ⟨g,hg⟩ := hvt (A 0) v
    have hu : G.Adj (g.symm u) (A 0) := by
      have h := g.symm.map_rel_iff.mpr huv
      simpa only [← hg,g.symm_apply_apply] using h
    have hw : G.Adj (A 0) (g.symm w) := by
      have h := g.symm.map_rel_iff.mpr hvw
      simpa only [← hg,g.symm_apply_apply] using h
    have hne' : g.symm u ≠ g.symm w := fun h => hne (g.symm.injective h)
    obtain ⟨C,h0,h1,h2⟩ := SC_two_path_coverage_at_branch hdeg A B hmem heq _ _ hu hw hne'
    refine ⟨g.toCopy.comp C,?_,?_,?_⟩
    · change g (C 0)=u
      rw [h0,g.apply_symm_apply]
    · change g (C 1)=v
      rw [h1,hg]
    · change g (C 2)=w
      rw [h2,g.apply_symm_apply]

  /- Vertex transitivity produces a fourth C12 at a clean theta666 branch.
  The proof only uses the explicit three-cycle coordinates and cubic degree.
  -/

  /- At the branch vertex the three theta neighbors exhaust cubic degree. -/
  have SF_branch_neighbors {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3) (A B : (cycleGraph 12).Copy G)
      (hmem : ∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ 6)
      (heq : ∀ i : Fin 12, i.val ≤ 6 → A i = B i) :
      G.neighborFinset (A 0) = {A 1,A 11,B 11} := by
    classical
    have hA : A 1 ≠ A 11 := fun h => (by decide : (1 : Fin 12) ≠ 11) (A.injective h)
    have hB : A 1 ≠ B 11 := by
      rw [heq 1 (by decide)]
      exact fun h => (by decide : (1 : Fin 12) ≠ 11) (B.injective h)
    have hAB : A 11 ≠ B 11 := by
      intro h
      have hc := (hmem 11).mp ⟨11,h.symm⟩
      omega
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr (A.toHom.map_rel' (by decide))
      · exact (G.mem_neighborFinset _ _).mpr (A.toHom.map_rel' (by decide))
      · rw [heq 0 (by decide)]
        exact (G.mem_neighborFinset _ _).mpr (B.toHom.map_rel' (by decide))
    · have hc : ({A 1,A 11,B 11} : Finset V).card = 3 := by simp [hA,hB,hAB]
      rw [hc]
      change G.degree (A 0) ≤ 3
      exact (hdeg (A 0)).le

  /- Transport the repeated interior two-path to a branch. At most one of the
  three displayed cycles uses that pair, so one transported support is fourth. -/
  have SF_fourth_cycle_at_branch {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
      (A B : (cycleGraph 12).Copy G)
      (hmem : ∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ 6)
      (heq : ∀ i : Fin 12, i.val ≤ 6 → A i = B i) :
      ∃ T E : (cycleGraph 12).Copy G,
        (∀ i : Fin 12, T i = if i.val ≤ 6 then A (0-i) else B i) ∧
        A 0 ∈ Set.range E ∧ Set.range E ≠ Set.range A ∧
        Set.range E ≠ Set.range B ∧ Set.range E ≠ Set.range T := by
    classical
    obtain ⟨T,hT⟩ := SC_third_cycle_coordinates A B hmem heq
    have hA11B : A 11 ∉ Set.range B := by
      intro h
      have hc := (hmem 11).mp h
      omega
    have hB11A : B 11 ∉ Set.range A := by
      rintro ⟨i,hi⟩
      have hi6 := (hmem i).mp ⟨11,hi.symm⟩
      have hidx : i=11 := B.injective ((heq i hi6).symm.trans hi)
      subst i
      omega
    have hA1T : A 1 ∉ Set.range T := by
      rintro ⟨i,hi⟩
      rw [hT] at hi
      split_ifs at hi with hi6
      · have hid := A.injective hi
        have hn : ∀ i : Fin 12, i.val ≤ 6 → 0-i ≠ 1 := by decide
        exact hn i hi6 hid
      · have hid : i=1 := B.injective (hi.trans (heq 1 (by decide)))
        subst i
        exact hi6 (by decide)
    have hN := SF_branch_neighbors hdeg A B hmem heq
    have hx : ∀ x, G.Adj (A 0) x → x=A 1 ∨ x=A 11 ∨ x=B 11 := by
      intro x hx
      have h := (G.mem_neighborFinset _ _).mpr hx
      rw [hN] at h
      simpa only [Finset.mem_insert,Finset.mem_singleton] using h
    have hAB : ∀ x, G.Adj (A 0) x → x ∈ Set.range A → x ∈ Set.range B → x=A 1 := by
      intro x hxG hxA hxB
      rcases hx x hxG with rfl | rfl | rfl
      · rfl
      · exact False.elim (hA11B hxB)
      · exact False.elim (hB11A hxA)
    have hAT : ∀ x, G.Adj (A 0) x → x ∈ Set.range A → x ∈ Set.range T → x=A 11 := by
      intro x hxG hxA hxT
      rcases hx x hxG with rfl | rfl | rfl
      · exact False.elim (hA1T hxT)
      · rfl
      · exact False.elim (hB11A hxA)
    have hBT : ∀ x, G.Adj (A 0) x → x ∈ Set.range B → x ∈ Set.range T → x=B 11 := by
      intro x hxG hxB hxT
      rcases hx x hxG with rfl | rfl | rfl
      · exact False.elim (hA1T hxT)
      · exact False.elim (hA11B hxB)
      · rfl
    obtain ⟨g,hg⟩ := hvt (A 1) (A 0)
    let C := g.toCopy.comp A
    let D := g.toCopy.comp B
    let u := g (A 0)
    let w := g (A 2)
    have huG : G.Adj (A 0) u := by
      rw [← hg]
      exact g.toHom.map_rel' (A.toHom.map_rel' (by decide))
    have hwG : G.Adj (A 0) w := by
      rw [← hg]
      exact g.toHom.map_rel' (A.toHom.map_rel' (by decide))
    have hne : u ≠ w := by
      intro h
      exact (by decide : (0 : Fin 12) ≠ 2) (A.injective (g.injective h))
    have huC : u ∈ Set.range C := ⟨0,rfl⟩
    have hwC : w ∈ Set.range C := ⟨2,rfl⟩
    have huD : u ∈ Set.range D := ⟨0,congrArg g (heq 0 (by decide)).symm⟩
    have hwD : w ∈ Set.range D := ⟨2,congrArg g (heq 2 (by decide)).symm⟩
    have hCbranch : A 0 ∈ Set.range C := ⟨1,hg⟩
    have hDbranch : A 0 ∈ Set.range D := ⟨1,(congrArg g (heq 1 (by decide)).symm).trans hg⟩
    have hCD : Set.range C ≠ Set.range D := by
      intro he
      have hm : g (A 11) ∈ Set.range C := ⟨11,rfl⟩
      rw [he] at hm
      obtain ⟨j,hj⟩ := hm
      exact hA11B ⟨j,g.injective hj⟩
    by_cases hC : Set.range C=Set.range A ∨ Set.range C=Set.range B ∨ Set.range C=Set.range T
    · by_cases hD : Set.range D=Set.range A ∨ Set.range D=Set.range B ∨ Set.range D=Set.range T
      · exfalso
        rcases hC with hCA | hCB | hCT <;> rcases hD with hDA | hDB | hDT
        · exact hCD (hCA.trans hDA.symm)
        · exact hne ((hAB u huG (hCA ▸ huC) (hDB ▸ huD)).trans
            (hAB w hwG (hCA ▸ hwC) (hDB ▸ hwD)).symm)
        · exact hne ((hAT u huG (hCA ▸ huC) (hDT ▸ huD)).trans
            (hAT w hwG (hCA ▸ hwC) (hDT ▸ hwD)).symm)
        · exact hne ((hAB u huG (hDA ▸ huD) (hCB ▸ huC)).trans
            (hAB w hwG (hDA ▸ hwD) (hCB ▸ hwC)).symm)
        · exact hCD (hCB.trans hDB.symm)
        · exact hne ((hBT u huG (hCB ▸ huC) (hDT ▸ huD)).trans
            (hBT w hwG (hCB ▸ hwC) (hDT ▸ hwD)).symm)
        · exact hne ((hAT u huG (hDA ▸ huD) (hCT ▸ huC)).trans
            (hAT w hwG (hDA ▸ hwD) (hCT ▸ hwC)).symm)
        · exact hne ((hBT u huG (hDB ▸ huD) (hCT ▸ huC)).trans
            (hBT w hwG (hDB ▸ hwD) (hCT ▸ hwC)).symm)
        · exact hCD (hCT.trans hDT.symm)
      · refine ⟨T,D,hT,hDbranch,?_,?_,?_⟩
        · intro h; exact hD (Or.inl h)
        · intro h; exact hD (Or.inr (Or.inl h))
        · intro h; exact hD (Or.inr (Or.inr h))
    · refine ⟨T,C,hT,hCbranch,?_,?_,?_⟩
      · intro h; exact hC (Or.inl h)
      · intro h; exact hC (Or.inr (Or.inl h))
      · intro h; exact hC (Or.inr (Or.inr h))

  /- A fourth shortest dodecagon through a six-arm theta endpoint forces
  an overlap of length two, three or five. The short-walk/chordlessness
  primitive follows the verified DodecagonTheta argument; finite NF_interval
  compatibility is independently checked here. -/

  have NF_step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide

  let NF_forward (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s + (d : Fin 12)) :=
    Nat.rec (motive := fun d => (cycleGraph 12).Walk s (s + (d : Fin 12)))
      (Walk.nil.copy rfl (by simp))
      (fun d p => p.concat (by simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_assoc] using (show ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) from by decide) (s + (d : Fin 12))))

  have NF_forward_length (s : Fin 12) (d : Nat) : (NF_forward s d).length = d := by
    induction d with
    | zero => simp [NF_forward]
    | succ d ih => simp [NF_forward, ih]

  have NF_arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
  have NF_short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide

  have NF_exists_short_base_walk (i j : Fin 12) :
      ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
    rcases NF_short_direction i j with hf | hr
    · exact ⟨(NF_forward i (j - i).val).copy rfl (NF_arc_ends i j), by simpa [NF_forward_length] using hf⟩
    · exact ⟨((NF_forward j (i - j).val).copy rfl (NF_arc_ends j i)).reverse, by simpa [NF_forward_length] using hr⟩

  have NF_cycle_through_edge_of_detour {V : Type} {G : SimpleGraph V}
      {x y : V} (hxy : G.Adj x y) (p : G.Walk y x)
      (havoid : s(x,y) ∉ p.edges) :
      ∃ q : G.Walk x x, q.IsCycle ∧ q.length ≤ p.length + 1 ∧
        s(x,y) ∈ q.edges ∧ (∀ v ∈ q.support, v ∈ x :: p.support) := by
    classical
    let q : G.Walk x x := p.bypass.cons hxy
    have hq : q.IsCycle := (Walk.cons_isCycle_iff _ _).mpr
      ⟨p.bypass_isPath, fun he => havoid (p.edges_bypass_subset_edges he)⟩
    refine ⟨q, hq, ?_, ?_, ?_⟩
    · change p.bypass.length + 1 ≤ p.length + 1
      exact Nat.add_le_add_right p.length_bypass_le_length 1
    · simp [q]
    · intro v hv
      simp only [q, Walk.support_cons, List.mem_cons] at hv ⊢
      rcases hv with hv | hv
      · exact Or.inl hv
      · exact Or.inr (p.support_bypass_subset_support hv)


  have NF_copy_adj_iff {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (c : (cycleGraph 12).Copy G) (i j : Fin 12) :
      G.Adj (c i) (c j) ↔ (cycleGraph 12).Adj i j := by
    constructor
    · intro hij
      by_contra hn
      obtain ⟨p, hpLen⟩ := NF_exists_short_base_walk j i
      have havoid : s(c i,c j) ∉ (p.map c.toHom).edges := by
        intro he
        rw [Walk.edges_map] at he
        obtain ⟨e, he, hmap⟩ := List.mem_map.mp he
        have heq : e = s(i,j) := Sym2.map.injective c.injective hmap
        subst e
        exact hn (p.adj_of_mem_edges he)
      obtain ⟨q, hq, hqLen, _, _⟩ :=
        NF_cycle_through_edge_of_detour hij (p.map c.toHom) havoid
      have hlo := hmin _ q hq
      simp only [Walk.length_map] at hqLen
      omega
    · exact c.toHom.map_rel'

  let NF_interval (s : Fin 12) (long : Bool) (i : Fin 12) : Prop :=
    (i-s).val ≤ if long then 6 else 1


  /- No three intervals of one or six edges have the required theta compatibility
  and use exactly two of the three branch neighbors. -/
  have NF_interval_obstruction : ∀ sA sB sT : Fin 12, ∀ a b t : Bool,
      NF_interval sA a 0 → NF_interval sB b 0 → NF_interval sT t 0 →
      (∀ i : Fin 12, i.val≤6 → (NF_interval sA a i ↔ NF_interval sB b i)) →
      (∀ i : Fin 12, NF_interval sT t i ↔
        if i.val≤6 then NF_interval sA a (0-i) else NF_interval sB b i) →
      ((NF_interval sA a 1 ∧ NF_interval sA a 11) ∨
        (NF_interval sA a 1 ∧ NF_interval sB b 11) ∨
        (NF_interval sA a 11 ∧ NF_interval sB b 11)) →
      ¬ (NF_interval sA a 1 ∧ NF_interval sA a 11 ∧ NF_interval sB b 11) → False := by
    decide

  have NF_small_or_interval {V : Type} [Fintype V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v≤3)
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
      (h16 : ¬ cycleGraph 16 ⊑ G)
      (hn : ¬ ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5) ∧ DT_CleanTheta G l)
      (C D : (cycleGraph 12).Copy G) (hne : Set.range C≠Set.range D)
      (hmeet : ∃ v, v∈Set.range C ∧ v∈Set.range D) :
      ∃ s : Fin 12, ∃ long : Bool, ∀ i : Fin 12,
        C i∈Set.range D ↔ NF_interval s long i := by
    have hmeet' : ∃ i, C i∈Set.range D := by
      obtain ⟨v,⟨i,hi⟩,hd⟩ := hmeet
      exact ⟨i,hi.symm ▸ hd⟩
    obtain ⟨s,l,hl,hpat⟩ :=
      CI_intersection_interval hdeg hmin C D hne hmeet'
    have hsmall : l.val≠2 ∧ l.val≠3 ∧ l.val≠5 := by
      have hnot (h : l.val=2 ∨ l.val=3 ∨ l.val=5) : False := by
        obtain ⟨A,B,_,_,hmem,heq⟩ := DT_align_interval hmin C D s l hl hpat
        exact hn ⟨l.val,h,A,B,hmem,heq⟩
      exact ⟨fun h => hnot (Or.inl h),fun h => hnot (Or.inr (Or.inl h)),
        fun h => hnot (Or.inr (Or.inr h))⟩
    have hfour : l.val≠4 := by
      intro h4
      obtain ⟨A,B,_,_,hmem,heq⟩ := DT_align_interval hmin C D s l hl hpat
      apply h16
      exact FO_cycle16_of_clean_four_overlap A B
        (fun i hi => heq i (by omega)) (fun i hi => by have h := (hmem i).mp hi; omega)
    have hlen : l.val=1 ∨ l.val=6 := by have hlt := l.isLt; omega
    rcases hlen with hlen | hlen
    · exact ⟨s,false,by simpa [NF_interval,hlen] using hpat⟩
    · exact ⟨s,true,by simpa [NF_interval,hlen] using hpat⟩

  /- The exact local fourth-cycle obstruction. No transitivity is assumed here. -/
  have NF_fourth_cycle_forces_smaller {V : Type} [Fintype V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v≤3)
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
      (h16 : ¬ cycleGraph 16 ⊑ G)
      (A B T : (cycleGraph 12).Copy G)
      (hmem : ∀ i : Fin 12, A i∈Set.range B ↔ i.val≤6)
      (heq : ∀ i : Fin 12, i.val≤6 → A i=B i)
      (hT : ∀ i : Fin 12, T i=if i.val≤6 then A (0-i) else B i)
      (E : (cycleGraph 12).Copy G) (hE0 : A 0∈Set.range E)
      (hEA : Set.range E≠Set.range A) (hEB : Set.range E≠Set.range B)
      (hET : Set.range E≠Set.range T) :
      ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5) ∧ DT_CleanTheta G l := by
    classical
    by_contra hn
    have hT0 : T 0=A 0 := by simpa using hT 0
    obtain ⟨sA,a,hA⟩ := NF_small_or_interval hdeg hmin h16 hn A E hEA.symm
      ⟨A 0,⟨0,rfl⟩,hE0⟩
    obtain ⟨sB,b,hB⟩ := NF_small_or_interval hdeg hmin h16 hn B E hEB.symm
      ⟨A 0,⟨0,(heq 0 (by decide)).symm⟩,hE0⟩
    obtain ⟨sT,t,hTs⟩ := NF_small_or_interval hdeg hmin h16 hn T E hET.symm
      ⟨A 0,⟨0,hT0⟩,hE0⟩
    have hcompatAB : ∀ i : Fin 12, i.val≤6 →
        (NF_interval sA a i ↔ NF_interval sB b i) := by
      intro i hi
      rw [←hA i,←hB i,heq i hi]
    have hcompatT : ∀ i : Fin 12, NF_interval sT t i ↔
        if i.val≤6 then NF_interval sA a (0-i) else NF_interval sB b i := by
      intro i
      rw [←hTs i,hT i]
      split_ifs with hi
      · exact hA (0-i)
      · exact hB i
    have hnA : A 1≠A 11 := fun h => (by decide : (1 : Fin 12)≠11) (A.injective h)
    have hnB : A 1≠B 11 := by
      rw [heq 1 (by decide)]
      exact fun h => (by decide : (1 : Fin 12)≠11) (B.injective h)
    have hnAB : A 11≠B 11 := by
      intro h
      have hh := (hmem 11).mp ⟨11,h.symm⟩
      omega
    have hNsub : ({A 1,A 11,B 11} : Finset V) ⊆ G.neighborFinset (A 0) := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr (A.toHom.map_rel' (by decide))
      · exact (G.mem_neighborFinset _ _).mpr (A.toHom.map_rel' (by decide))
      · rw [heq 0 (by decide)]
        exact (G.mem_neighborFinset _ _).mpr (B.toHom.map_rel' (by decide))
    have hN : G.neighborFinset (A 0)={A 1,A 11,B 11} := by
      symm
      apply Finset.eq_of_subset_of_card_le hNsub
      have hc : ({A 1,A 11,B 11} : Finset V).card=3 := by simp [hnA,hnB,hnAB]
      rw [hc]
      exact hdeg (A 0)
    obtain ⟨k,hk⟩ := hE0
    have htwoNe : E (k+1)≠E (k+11) := by
      intro h
      have hf : ∀ k : Fin 12, k+1≠k+11 := by decide
      exact hf k (E.injective h)
    have hused (j : Fin 12) (hj : (cycleGraph 12).Adj k j) :
        E j=A 1 ∨ E j=A 11 ∨ E j=B 11 := by
      have hm : E j∈G.neighborFinset (A 0) :=
        (G.mem_neighborFinset _ _).mpr (by rw [←hk]; exact E.toHom.map_rel' hj)
      rw [hN] at hm
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
    have hnext : ∀ k : Fin 12, (cycleGraph 12).Adj k (k+1) := by decide
    have hprev : ∀ k : Fin 12, (cycleGraph 12).Adj k (k+11) := by decide
    have hx := hused (k+1) (hnext k)
    have hy := hused (k+11) (hprev k)
    have hsome : (A 1∈Set.range E ∧ A 11∈Set.range E) ∨
        (A 1∈Set.range E ∧ B 11∈Set.range E) ∨
        (A 11∈Set.range E ∧ B 11∈Set.range E) := by
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
      all_goals first
        | exact False.elim (htwoNe (hx.trans hy.symm))
        | exact Or.inl ⟨⟨k+1,hx⟩,⟨k+11,hy⟩⟩
        | exact Or.inl ⟨⟨k+11,hy⟩,⟨k+1,hx⟩⟩
        | exact Or.inr (Or.inl ⟨⟨k+1,hx⟩,⟨k+11,hy⟩⟩)
        | exact Or.inr (Or.inl ⟨⟨k+11,hy⟩,⟨k+1,hx⟩⟩)
        | exact Or.inr (Or.inr ⟨⟨k+1,hx⟩,⟨k+11,hy⟩⟩)
        | exact Or.inr (Or.inr ⟨⟨k+11,hy⟩,⟨k+1,hx⟩⟩)
    have hnotall : ¬ (A 1∈Set.range E ∧ A 11∈Set.range E ∧ B 11∈Set.range E) := by
      rintro ⟨⟨i,hi⟩,⟨j,hj⟩,⟨l,hl⟩⟩
      have hia : (cycleGraph 12).Adj k i := (NF_copy_adj_iff hmin E k i).mp
        (by rw [hk,hi]; exact (G.mem_neighborFinset _ _).mp (hNsub (by simp)))
      have hja : (cycleGraph 12).Adj k j := (NF_copy_adj_iff hmin E k j).mp
        (by rw [hk,hj]; exact (G.mem_neighborFinset _ _).mp (hNsub (by simp)))
      have hla : (cycleGraph 12).Adj k l := (NF_copy_adj_iff hmin E k l).mp
        (by rw [hk,hl]; exact (G.mem_neighborFinset _ _).mp (hNsub (by simp)))
      have hfinite : ∀ k i j l : Fin 12, (cycleGraph 12).Adj k i →
          (cycleGraph 12).Adj k j → (cycleGraph 12).Adj k l → i=j ∨ i=l ∨ j=l := by decide
      rcases hfinite k i j l hia hja hla with hij | hil | hjl
      · exact hnA (hi.symm.trans (hij ▸ hj))
      · exact hnB (hi.symm.trans (hil ▸ hl))
      · exact hnAB (hj.symm.trans (hjl ▸ hl))
    apply NF_interval_obstruction sA sB sT a b t
      ((hA 0).mp ⟨k,hk⟩) ((hB 0).mp (by rw [←heq 0 (by decide)]; exact ⟨k,hk⟩))
      ((hTs 0).mp (by rw [hT0]; exact ⟨k,hk⟩)) hcompatAB hcompatT
    · simpa only [←hA 1,←hA 11,←hB 11] using hsome
    · simpa only [←hA 1,←hA 11,←hB 11] using hnotall


  /- A finite cubic vertex-transitive clean theta666 forces one of the smaller
  clean theta overlap types. This is a structural reduction only; none of the
  remaining types 2, 3, 5 is closed here. -/

  /- The theta666 alternative is redundant once the three smaller alternatives
  are available, using vertex transitivity to force a fourth cycle at a branch. -/
  have SE_clean_theta_six_forces_smaller {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
      (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
      (h16 : ¬ cycleGraph 16 ⊑ G)
      (htheta : DT_CleanTheta G 6) :
      ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5) ∧ DT_CleanTheta G l := by
    obtain ⟨A,B,hmem,heq⟩ := htheta
    obtain ⟨T,E,hT,hE0,hEA,hEB,hET⟩ :=
      SF_fourth_cycle_at_branch G hdeg hvt A B hmem heq
    exact NF_fourth_cycle_forces_smaller
      (fun v => Nat.le_of_eq (hdeg v)) hmin h16 A B T hmem heq hT E hE0 hEA hEB hET

  have SE_cycle_length_ge_twelve {V : Type} {G : SimpleGraph V}
      (hbip : G.IsBipartite) (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
      (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G) :
      ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length := by
    intro v q hq
    have h3 := hq.three_le_length
    obtain ⟨n,hn⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
    by_contra hlt
    have hcases : q.length=4 ∨ q.length=6 ∨ q.length=8 ∨ q.length=10 := by omega
    rcases hcases with hL | hL | hL | hL
    · exact h4 ((cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨v,q,hq,hL⟩)
    · exact h6 ((cycleGraph_isContained_iff (by decide : 2 < 6)).mpr ⟨v,q,hq,hL⟩)
    · exact h8 ((cycleGraph_isContained_iff (by decide : 2 < 8)).mpr ⟨v,q,hq,hL⟩)
    · exact h10 ((cycleGraph_isContained_iff (by decide : 2 < 10)).mpr ⟨v,q,hq,hL⟩)

  /- The original forbidden-cycle hypotheses and repeated two-path overlap
  force precisely one of the three smaller clean theta types. -/
  have SE_theta_data_of_forbidden_not_unique_two_three {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
      (hbip : G.IsBipartite)
      (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
      (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
      (h16 : ¬ cycleGraph 16 ⊑ G)
      (hfail : ¬ ∀ C D : (cycleGraph 12).Copy G,
        C 0 = D 0 → C 1 = D 1 → C 2 = D 2 → Set.range C = Set.range D) :
      ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5) ∧
        ∃ A B : (cycleGraph 12).Copy G,
          (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
          (∀ i : Fin 12, i.val ≤ l → A i = B i) := by
    have hsmall : ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5) ∧ DT_CleanTheta G l := by
      obtain ⟨l,hl,hclean⟩ := DT_clean_theta_of_forbidden_not_unique_two
        G hdeg hbip h4 h6 h8 h10 h16 hfail
      rcases hl with rfl | rfl | rfl | rfl
      · exact ⟨2,Or.inl rfl,hclean⟩
      · exact ⟨3,Or.inr (Or.inl rfl),hclean⟩
      · exact ⟨5,Or.inr (Or.inr rfl),hclean⟩
      · exact SE_clean_theta_six_forces_smaller G hdeg hvt
          (SE_cycle_length_ge_twelve hbip h4 h6 h8 h10) h16 hclean
    simpa only [DT_CleanTheta] using hsmall
  exact SE_theta_data_of_forbidden_not_unique_two_three G hdeg hvt hbip h4 h6 h8 h10 h16 hfail


/-- Clean theta with shared arm length 2. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    cycleGraph 12 ⊑ G →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ v : V, ∃ c : (cycleGraph 12).Copy G, c 0 = v) →
    (∀ c : (cycleGraph 12).Copy G, ∃ w : Fin 12 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 12, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 12, G.Adj u (w i) → G.Adj u (w j) → i = j)) →
    (∀ c1 c2 : (cycleGraph 12).Copy G,
      c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → c1 3 = c2 3 → c1 4 = c2 4 →
      c1 5 = c2 5 ∨ c1 11 = c2 11) →
    Even (Fintype.card V) →
    126 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    (∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e) →
    (∃ a b : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, a i ∈ Set.range b ↔ i.val ≤ 2) ∧
      (∀ i : Fin 12, i.val ≤ 2 → a i = b i)) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- Clean theta with shared arm length 3. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    cycleGraph 12 ⊑ G →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ v : V, ∃ c : (cycleGraph 12).Copy G, c 0 = v) →
    (∀ c : (cycleGraph 12).Copy G, ∃ w : Fin 12 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 12, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 12, G.Adj u (w i) → G.Adj u (w j) → i = j)) →
    (∀ c1 c2 : (cycleGraph 12).Copy G,
      c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → c1 3 = c2 3 → c1 4 = c2 4 →
      c1 5 = c2 5 ∨ c1 11 = c2 11) →
    Even (Fintype.card V) →
    126 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    (∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e) →
    (∃ a b : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, a i ∈ Set.range b ↔ i.val ≤ 3) ∧
      (∀ i : Fin 12, i.val ≤ 3 → a i = b i)) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- Clean theta with shared arm length 5. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    cycleGraph 12 ⊑ G →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ v : V, ∃ c : (cycleGraph 12).Copy G, c 0 = v) →
    (∀ c : (cycleGraph 12).Copy G, ∃ w : Fin 12 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 12, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 12, G.Adj u (w i) → G.Adj u (w j) → i = j)) →
    (∀ c1 c2 : (cycleGraph 12).Copy G,
      c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → c1 3 = c2 3 → c1 4 = c2 4 →
      c1 5 = c2 5 ∨ c1 11 = c2 11) →
    Even (Fintype.card V) →
    126 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    (∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e) →
    (∃ a b : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, a i ∈ Set.range b ↔ i.val ≤ 5) ∧
      (∀ i : Fin 12, i.val ≤ 5 → a i = b i)) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2.H3 := by
  intro htwo hthree hfive V G _ _ hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10
    h12 h16 hcover hcollar hoverlap heven hsize hpow hprime hinvol htriple hfail
  obtain ⟨l,hl,hclean⟩ := extract_clean_theta_three G hdeg htrans hbip h4 h6 h8 h10 h16 hfail
  rcases hl with rfl | rfl | rfl
  · exact htwo V G hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h12 h16
      hcover hcollar hoverlap heven hsize hpow hprime hinvol htriple hclean
  · exact hthree V G hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h12 h16
      hcover hcollar hoverlap heven hsize hpow hprime hinvol htriple hclean
  · exact hfive V G hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h12 h16
      hcover hcollar hoverlap heven hsize hpow hprime hinvol htriple hclean

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
