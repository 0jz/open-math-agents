import OMAStatements.S_arxiv_2207_06244
import Mathlib

namespace OMA.Aux220706244

open SimpleGraph OMA.S_arxiv_2207_06244

variable {V : Type*} {G : SimpleGraph V}

lemma walkSign_nil (sign : Sym2 V → ℤˣ) (u : V) :
    walkSign sign (Walk.nil : G.Walk u u) = 1 := by
  simp [walkSign]

lemma walkSign_cons (sign : Sym2 V → ℤˣ) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    walkSign sign (Walk.cons h p) = sign s(u, v) * walkSign sign p := by
  simp [walkSign]

lemma walkSign_append (sign : Sym2 V → ℤˣ) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkSign sign (p.append q) = walkSign sign p * walkSign sign q := by
  simp [walkSign, Walk.edges_append]

lemma walkSign_reverse (sign : Sym2 V → ℤˣ) {u v : V} (p : G.Walk u v) :
    walkSign sign p.reverse = walkSign sign p := by
  simp [walkSign, Walk.edges_reverse, List.prod_reverse]

/-- Closing a path with an edge gives a closed walk of sign one. -/
lemma walkSign_cons_path (sign : Sym2 V → ℤˣ)
    (hbal : ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkSign sign c = 1)
    {u w : V} (ha : G.Adj u w) (q : G.Walk w u) (hq : q.IsPath) :
    walkSign sign (Walk.cons ha q) = 1 := by
  by_cases he : s(u, w) ∈ q.edges
  · cases q with
    | nil => simp at he
    | @cons _ x _ h' q' =>
      rw [Walk.cons_isPath_iff] at hq
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with he | he
      · have hx : x = u := by
          rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 ha.ne
          · exact h1.symm
        subst hx
        have hnil : q' = Walk.nil := by
          cases q' with
          | nil => rfl
          | cons h2 q2 =>
            exact absurd (Walk.end_mem_support q2) ((Walk.cons_isPath_iff _ _).mp hq.1).2
        subst hnil
        have hsw : s(w, x) = s(x, w) := Sym2.eq_swap
        rw [walkSign_cons, walkSign_cons, walkSign_nil, mul_one, hsw, Int.units_mul_self]
      · exact absurd (Walk.snd_mem_support_of_mem_edges q' he) hq.2
  · exact hbal u _ ((Walk.cons_isCycle_iff q ha).mpr ⟨hq, he⟩)

lemma walkSign_bypass [DecidableEq V] (sign : Sym2 V → ℤˣ)
    (hbal : ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkSign sign c = 1)
    {u v : V} (p : G.Walk u v) : walkSign sign p.bypass = walkSign sign p := by
  induction p with
  | nil => rfl
  | cons ha p ih =>
    simp only [Walk.bypass]
    split_ifs with hs
    · have hspec := Walk.take_spec p.bypass hs
      have h1 := walkSign_cons_path sign hbal ha (p.bypass.takeUntil _ hs)
        ((Walk.bypass_isPath p).takeUntil hs)
      rw [walkSign_cons] at h1
      rw [walkSign_cons, ← ih]
      conv_rhs => rw [← hspec]
      rw [walkSign_append, ← mul_assoc, h1, one_mul]
    · rw [walkSign_cons, walkSign_cons, ih]

lemma walkSign_closed (sign : Sym2 V → ℤˣ)
    (hbal : ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkSign sign c = 1)
    {v : V} (c : G.Walk v v) : walkSign sign c = 1 := by
  classical
  rw [← walkSign_bypass sign hbal c]
  have h := Walk.bypass_isPath c
  rw [Walk.isPath_iff_nil] at h
  rw [Walk.nil_iff_eq_nil.mp h]
  exact walkSign_nil sign v

lemma sign_eq_of_walks (sign : Sym2 V → ℤˣ)
    (hbal : ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkSign sign c = 1)
    {r r' u v : V} (hr : r = r') (p : G.Walk r u) (q : G.Walk r' v) (huv : G.Adj u v) :
    sign s(u, v) = walkSign sign p * walkSign sign q := by
  subst hr
  have h := walkSign_closed sign hbal (p.append (Walk.cons huv q.reverse))
  rw [walkSign_append, walkSign_cons, walkSign_reverse] at h
  have ha := Int.units_mul_self (walkSign sign p)
  have hb := Int.units_mul_self (walkSign sign q)
  have h2 : sign s(u, v) = walkSign sign p *
      (walkSign sign p * (sign s(u, v) * walkSign sign q)) * walkSign sign q := by
    calc sign s(u, v) = (walkSign sign p * walkSign sign p) * sign s(u, v) *
          (walkSign sign q * walkSign sign q) := by rw [ha, hb, one_mul, mul_one]
      _ = _ := by ac_rfl
  rw [h2, h, mul_one]

lemma forward (G : SimpleGraph V) (sign : Sym2 V → ℤˣ)
    (hbal : ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkSign sign c = 1) :
    ∃ label : V → ℤˣ, ∀ (u v : V), G.Adj u v → sign s(u, v) = label u * label v := by
  classical
  have hroot : ∀ v, G.Reachable (G.connectedComponentMk v).out v := fun v =>
    ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))
  refine ⟨fun v => walkSign sign (hroot v).some, ?_⟩
  intro u v huv
  have hr : (G.connectedComponentMk u).out = (G.connectedComponentMk v).out := by
    rw [ConnectedComponent.connectedComponentMk_eq_of_adj huv]
  exact sign_eq_of_walks sign hbal hr (hroot u).some (hroot v).some huv

lemma backward (G : SimpleGraph V) (sign : Sym2 V → ℤˣ)
    (h : ∃ label : V → ℤˣ, ∀ (u v : V), G.Adj u v → sign s(u, v) = label u * label v) :
    ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkSign sign c = 1 := by
  obtain ⟨label, hl⟩ := h
  have key : ∀ (u v : V) (p : G.Walk u v), walkSign sign p = label u * label v := by
    intro u v p
    induction p with
    | nil => rw [walkSign_nil, Int.units_mul_self]
    | cons h p ih =>
      rw [walkSign_cons, ih, hl _ _ h, mul_assoc, ← mul_assoc (label _) (label _) (label _),
        Int.units_mul_self, one_mul]
  intro v c _
  rw [key, Int.units_mul_self]

end OMA.Aux220706244

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_06244.main := by
  intro V G sign
  exact ⟨OMA.Aux220706244.forward G sign, OMA.Aux220706244.backward G sign⟩
