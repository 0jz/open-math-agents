import OMAStatements.S_arxiv_2207_06244
import Mathlib

namespace OMA.S_arxiv_2207_06244

open SimpleGraph
open scoped Sym2

private lemma units_int_mul_self (ε : ℤˣ) : ε * ε = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> decide

private lemma walkSign_append {V : Type*} {G : SimpleGraph V} {u v w : V}
    (sign : Sym2 V → ℤˣ) (p : G.Walk u v) (q : G.Walk v w) :
    walkSign sign (p.append q) = walkSign sign p * walkSign sign q := by
  simp [walkSign, Walk.edges_append]

private lemma walkSign_reverse {V : Type*} {G : SimpleGraph V} {u v : V}
    (sign : Sym2 V → ℤˣ) (p : G.Walk u v) :
    walkSign sign p.reverse = walkSign sign p := by
  induction p with
  | nil => simp [walkSign]
  | cons h p ih =>
    rw [Walk.reverse_cons, walkSign_append, ih]
    simp only [walkSign, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Sym2.eq_swap]
    rw [mul_comm]

private lemma walkSign_of_label {V : Type*} {G : SimpleGraph V} (sign : Sym2 V → ℤˣ)
    (label : V → ℤˣ) (hlabel : ∀ u v, G.Adj u v → sign s(u, v) = label u * label v)
    {u v : V} (p : G.Walk u v) :
    walkSign sign p = label u * label v := by
  induction p with
  | nil => simp [walkSign]
  | @cons u w v h p ih =>
    simp only [walkSign, Walk.edges_cons, List.map_cons, List.prod_cons]
    change sign s(u, w) * walkSign sign p = label u * label v
    rw [hlabel u w h, ih]
    calc label u * label w * (label w * label v)
        = label u * (label w * label w) * label v := by simp only [mul_assoc]
      _ = label u * 1 * label v := by rw [units_int_mul_self]
      _ = label u * label v := by rw [mul_one]

private lemma split_of_not_nodup {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (sign : Sym2 V → ℤˣ) {w v : V} (q : G.Walk w v) (hdup : ¬ q.support.Nodup) :
    ∃ (z : V) (q1 : G.Walk w z) (c : G.Walk z z) (q2 : G.Walk z v),
      0 < c.length ∧
      q1.length + c.length + q2.length = q.length ∧
      walkSign sign q = walkSign sign q1 * walkSign sign c * walkSign sign q2 := by
  induction q with
  | nil =>
    exfalso
    exact hdup (by simp)
  | @cons u x v h q' ih =>
    rw [Walk.support_cons, List.nodup_cons] at hdup
    by_cases hu : u ∈ q'.support
    · refine ⟨u, Walk.nil, Walk.cons h (q'.takeUntil u hu), q'.dropUntil u hu, ?_, ?_, ?_⟩
      · simp
      · have hlen : (q'.takeUntil u hu).length + (q'.dropUntil u hu).length = q'.length := by
          rw [← Walk.length_append, Walk.take_spec]
        simp only [Walk.length_nil, Walk.length_cons, zero_add]
        omega
      · have hwalk : Walk.cons h q' = (Walk.cons h (q'.takeUntil u hu)).append (q'.dropUntil u hu) := by
          rw [Walk.cons_append, Walk.take_spec]
        rw [hwalk, walkSign_append]
        simp [walkSign]
    · have hdup' : ¬ q'.support.Nodup := fun hnd => hdup ⟨hu, hnd⟩
      obtain ⟨z, q1, c, q2, hcpos, hlen, hsign⟩ := ih hdup'
      refine ⟨z, Walk.cons h q1, c, q2, hcpos, ?_, ?_⟩
      · simp only [Walk.length_cons]
        omega
      · simp only [walkSign, Walk.edges_cons, List.map_cons, List.prod_cons] at hsign ⊢
        rw [hsign]
        simp [mul_assoc]

private lemma isCycle_of_cons_path {V : Type*} {G : SimpleGraph V} {v w : V}
    (h : G.Adj v w) (q : G.Walk w v) (hnd : q.support.Nodup) (hlen : 2 ≤ q.length) :
    (Walk.cons h q).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨?_, by simp, by simpa using hnd⟩
  rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
  have hqpath : q.IsPath := Walk.IsPath.mk' hnd
  refine ⟨?_, hqpath.isTrail.edges_nodup⟩
  intro hmem
  cases q with
  | nil => simp at hlen
  | @cons _ u _ h2 q' =>
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rw [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | hmem'
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · exact G.ne_of_adj h rfl
      · cases q' with
        | nil => simp at hlen
        | @cons _ z _ h3 q'' =>
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (Walk.end_mem_support q'')
    · exact hnd.1 (Walk.snd_mem_support_of_mem_edges q' hmem')

private lemma walkSign_closed_eq_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (sign : Sym2 V → ℤˣ)
    (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkSign sign c = 1) :
    ∀ (n : ℕ) (v : V) (p : G.Walk v v), p.length = n → walkSign sign p = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v p hp_len
    cases p with
    | nil => simp [walkSign]
    | @cons _ w _ h q =>
      by_cases hqlen1 : q.length ≤ 1
      · cases q with
        | nil => exact absurd rfl (G.ne_of_adj h)
        | @cons _ u _ h2 q' =>
          cases q' with
          | nil =>
            simp only [walkSign, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
              List.prod_cons, List.prod_nil, mul_one, Sym2.eq_swap]
            exact units_int_mul_self _
          | cons _ _ =>
            simp at hqlen1
      · by_cases hnd : q.support.Nodup
        · exact hcyc v (Walk.cons h q) (isCycle_of_cons_path h q hnd (by omega))
        · obtain ⟨z, q1, c, q2, hcpos, hlen_sum, hsign_q⟩ := split_of_not_nodup sign q hnd
          have hc_lt : c.length < n := by
            simp only [Walk.length_cons] at hp_len
            omega
          have hc1 : walkSign sign c = 1 := ih c.length hc_lt z c rfl
          let p' : G.Walk v v := (Walk.cons h q1).append q2
          have hp'_lt : p'.length < n := by
            simp only [p', Walk.length_append, Walk.length_cons]
            simp only [Walk.length_cons] at hp_len
            omega
          have hp'1 : walkSign sign p' = 1 := ih p'.length hp'_lt v p' rfl
          have hp_eq : walkSign sign (Walk.cons h q) = walkSign sign p' * walkSign sign c := by
            have h1 : walkSign sign (Walk.cons h q) = sign s(v, w) * walkSign sign q := by
              simp [walkSign]
            have h2 : walkSign sign p' = sign s(v, w) * walkSign sign q1 * walkSign sign q2 := by
              simp only [p', walkSign_append]
              simp [walkSign, mul_assoc]
            rw [h1, hsign_q, h2, hc1, mul_one, mul_one, mul_assoc]
          rw [hp_eq, hp'1, hc1, mul_one]

private lemma walkSign_cast {V : Type*} {G : SimpleGraph V} (sign : Sym2 V → ℤˣ)
    {u u' v : V} (h : u = u') (p : G.Walk u v) :
    walkSign sign (h ▸ p) = walkSign sign p := by
  subst h
  rfl

lemma solution_aux : ∀ {V : Type*} (G : SimpleGraph V) (sign : Sym2 V → ℤˣ),
    (∀ (v : V) (c : G.Walk v v), c.IsCycle → walkSign sign c = 1) ↔
      ∃ label : V → ℤˣ, ∀ (u v : V), G.Adj u v → sign s(u, v) = label u * label v := by
  intro V G sign
  classical
  constructor
  · intro hcyc
    let rep : V → V := fun v => (G.connectedComponentMk v).out
    have hreach : ∀ v : V, G.Reachable (rep v) v := by
      intro v
      have h1 : G.connectedComponentMk (rep v) = G.connectedComponentMk v :=
        Quot.out_eq (G.connectedComponentMk v)
      exact ConnectedComponent.exact h1
    let w : ∀ v, G.Walk (rep v) v := fun v => Classical.choice (hreach v)
    let label : V → ℤˣ := fun v => walkSign sign (w v)
    refine ⟨label, ?_⟩
    intro u v huv
    have hrep_eq : rep u = rep v := by
      simp only [rep]
      congr 1
      exact ConnectedComponent.eq.mpr huv.reachable
    let wv' : G.Walk (rep u) v := hrep_eq.symm ▸ w v
    have hsign_wv' : walkSign sign wv' = label v :=
      walkSign_cast sign hrep_eq.symm (w v)
    let c : G.Walk (rep u) (rep u) :=
      (w u).append ((Walk.cons huv Walk.nil).append wv'.reverse)
    have hc1 : walkSign sign c = 1 :=
      walkSign_closed_eq_one sign hcyc c.length (rep u) c rfl
    have hstep : walkSign sign (Walk.cons huv Walk.nil) = sign s(u, v) := by
      simp [walkSign]
    have hprod : label u * (sign s(u, v) * label v) = 1 := by
      have hc2 : walkSign sign (w u) * (walkSign sign (Walk.cons huv Walk.nil) *
          walkSign sign wv'.reverse) = 1 := by
        simpa only [c, walkSign_append] using hc1
      rw [hstep, walkSign_reverse, hsign_wv'] at hc2
      exact hc2
    calc sign s(u, v) = 1 * sign s(u, v) * 1 := by simp
      _ = (label u * label u) * sign s(u, v) * (label v * label v) := by
          rw [units_int_mul_self, units_int_mul_self]
      _ = label u * (label u * (sign s(u, v) * label v)) * label v := by
          simp only [mul_assoc]
      _ = label u * 1 * label v := by rw [hprod]
      _ = label u * label v := by rw [mul_one]
  · rintro ⟨label, hlabel⟩ v c _
    rw [walkSign_of_label sign label hlabel c, units_int_mul_self]

end OMA.S_arxiv_2207_06244

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_06244.main := OMA.S_arxiv_2207_06244.solution_aux
