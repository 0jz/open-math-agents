import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Support-count and shared-two-path cases of the girth-twelve branch

H1 is the direct unique-dodecagon-factor theorem, and H2 is the direct C32
closure for exactly two dodecagon supports through every vertex. H4 closes the
triple-support case when a two-edge path determines its dodecagon support.
H3 retains every original global premise, triple witness, and failure of
two-path uniqueness. Its new structural premise leaves full ordered two-path
C12 coverage or a clean five-edge overlap. A missing-coverage graph with a
triple instead forces theta5 or an actual C32; the latter closes it. Both
remaining regimes are open. The nested theta reduction is folded here so
all reductions depend only on already merged parents. The reusable theta2
lemma also proves full coverage and four distinct supports per vertex.
Vertex transitivity supplies two supports everywhere when uniqueness fails;
in the absence of a triple, those two exhaust all supports.
The original parent geometry and attribution are retained from merged PR #174580.
The q1 arithmetic mechanism is attributed to Jonas Jakob Gebendorfer's
first-return theorem and numerical ledger in the separate H1 proof.
-/


namespace ThetaTwoInline
open SimpleGraph Function
open Fin.NatCast

/- Theta2 rich data, with every auxiliary definition local to this proof. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 1000000 in
lemma theta_two_rich_data {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
    (htheta : ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i∈Set.range B ↔ i.val≤2) ∧
      (∀ i : Fin 12, i.val≤2 → A i=B i)) :
    (∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ C : (cycleGraph 12).Copy G, C 0=x ∧ C 1=v ∧ C 2=y) ∧
    (∀ v, ∃ A B C D : (cycleGraph 12).Copy G,
      v∈Set.range A ∧ v∈Set.range B ∧ v∈Set.range C ∧ v∈Set.range D ∧
      Set.range A≠Set.range B ∧ Set.range A≠Set.range C ∧ Set.range A≠Set.range D ∧
      Set.range B≠Set.range C ∧ Set.range B≠Set.range D ∧ Set.range C≠Set.range D) := by
  classical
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


  let DT_CleanTheta {V : Type} (G : SimpleGraph V) (l : ℕ) : Prop :=
    ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
      (∀ i : Fin 12, i.val ≤ l → A i = B i)
  have NF_step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide

  let NF_forward (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s + (d : Fin 12)) :=
    Nat.rec (motive := fun d => (cycleGraph 12).Walk s (s + (d : Fin 12)))
      (Walk.nil.copy rfl (by simp))
      (fun d p => p.concat (by simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_assoc] using
        (show ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) from by decide) (s + (d : Fin 12))))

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

  /- Finite incidence gives C12 two-path coverage from a clean theta2. -/

  let TC_TurnSupport {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
    ∀ x y, G.Adj v x → G.Adj v y → x ≠ y →
      ∃ C : (cycleGraph 12).Copy G,
        v ∈ Set.range C ∧ x ∈ Set.range C ∧ y ∈ Set.range C

  have TC_range_comp_iso {V : Type} {G : SimpleGraph V}
      (g : G ≃g G) (C : (cycleGraph 12).Copy G) (x : V) :
      g x ∈ Set.range (g.toCopy.comp C) ↔ x ∈ Set.range C := by
    constructor
    · rintro ⟨i,hi⟩; exact ⟨i,g.injective hi⟩
    · rintro ⟨i,hi⟩; exact ⟨i,congrArg g hi⟩

  have TC_turnSupport_map {V : Type} {G : SimpleGraph V}
      (g : G ≃g G) {v : V} (h : TC_TurnSupport G v) : TC_TurnSupport G (g v) := by
    intro x y hx hy hxy
    have hx' : G.Adj v (g.symm x) := by simpa using g.symm.map_rel_iff.mpr hx
    have hy' : G.Adj v (g.symm y) := by simpa using g.symm.map_rel_iff.mpr hy
    obtain ⟨C,hv,hu,hw⟩ := h (g.symm x) (g.symm y) hx' hy'
      (fun he => hxy (g.symm.injective he))
    refine ⟨g.toCopy.comp C,(TC_range_comp_iso g C v).mpr hv,?_,?_⟩
    · simpa using (TC_range_comp_iso g C (g.symm x)).mpr hu
    · simpa using (TC_range_comp_iso g C (g.symm y)).mpr hw

  /- Align a shortest-cycle support along an actual ordered two-edge path. -/
  have TC_align_two_path {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (C : (cycleGraph 12).Copy G) {x v y : V}
      (hxv : G.Adj x v) (hvy : G.Adj v y) (hne : x ≠ y)
      (hx : x ∈ Set.range C) (hv : v ∈ Set.range C) (hy : y ∈ Set.range C) :
      ∃ D : (cycleGraph 12).Copy G, D 0=x ∧ D 1=v ∧ D 2=y ∧
        Set.range D = Set.range C := by
    obtain ⟨i,hi⟩ := hv
    obtain ⟨j,hj⟩ := hx
    obtain ⟨k,hk⟩ := hy
    have hij : (cycleGraph 12).Adj i j := (NF_copy_adj_iff hmin C i j).mp
      (by simpa [hi,hj] using hxv.symm)
    have hik : (cycleGraph 12).Adj i k := (NF_copy_adj_iff hmin C i k).mp
      (by simpa [hi,hk] using hvy)
    have hjk : j≠k := by intro he; apply hne; exact hj.symm.trans ((congrArg C he).trans hk)
    have hfinite : ∀ i j k : Fin 12, (cycleGraph 12).Adj i j →
        (cycleGraph 12).Adj i k → j≠k → ∃ flip : Bool,
        DT_reindex j flip 0=j ∧ DT_reindex j flip 1=i ∧
        DT_reindex j flip 2=k := by decide
    obtain ⟨flip,h0,h1,h2⟩ := hfinite i j k hij hik hjk
    refine ⟨DT_reparam C j flip,?_,?_,?_,DT_range_reparam C j flip⟩
    · change C (DT_reindex j flip 0)=x; rw [h0,hj]
    · change C (DT_reindex j flip 1)=v; rw [h1,hi]
    · change C (DT_reindex j flip 2)=y; rw [h2,hk]

  let TC_copiesAt {V : Type} [Fintype V] (G : SimpleGraph V)
      (v : V) : Finset ((cycleGraph 12).Copy G) := by
    classical
    exact Finset.univ.filter (fun C => v ∈ Set.range C)

  have TC_mem_copiesAt {V : Type} [Fintype V] (G : SimpleGraph V)
      (v : V) (C : (cycleGraph 12).Copy G) : C∈TC_copiesAt G v ↔ v∈Set.range C := by
    classical
    simp [TC_copiesAt]

  let TC_copyEquiv {V : Type} {G : SimpleGraph V} (g : G ≃g G) :
      (cycleGraph 12).Copy G ≃ (cycleGraph 12).Copy G := {
    toFun C := g.toCopy.comp C
    invFun C := g.symm.toCopy.comp C
    left_inv C := by ext i; exact g.symm_apply_apply (C i)
    right_inv C := by ext i; exact g.apply_symm_apply (C i)
  }

  /- Vertex transitivity makes labelled C12 incidence cardinalities uniform. -/
  have TC_copiesAt_card_eq {V : Type} [Fintype V] {G : SimpleGraph V}
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) (v w : V) :
      (TC_copiesAt G v).card = (TC_copiesAt G w).card := by
    classical
    obtain ⟨g,hg⟩ := hvt v w
    have heq : (TC_copiesAt G v).map (TC_copyEquiv g).toEmbedding = TC_copiesAt G w := by
      ext C
      simp only [Finset.mem_map_equiv, TC_mem_copiesAt]
      change v ∈ Set.range (g.symm.toCopy.comp C) ↔ w ∈ Set.range C
      rw [← hg]
      simpa using (TC_range_comp_iso g.symm C (g v))
    rw [← heq,Finset.card_map]

  /- In a finite vertex-transitive graph, universal C12 incidence is symmetric. -/
  have TC_incidence_reverse {V : Type} [Fintype V] {G : SimpleGraph V}
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) {v w : V}
      (h : ∀ C : (cycleGraph 12).Copy G, v∈Set.range C → w∈Set.range C) :
      ∀ C : (cycleGraph 12).Copy G, w∈Set.range C → v∈Set.range C := by
    classical
    have hsub : TC_copiesAt G v ⊆ TC_copiesAt G w := by
      intro C hC
      exact (TC_mem_copiesAt G w C).mpr (h C ((TC_mem_copiesAt G v C).mp hC))
    have heq := Finset.eq_of_subset_of_card_le hsub (TC_copiesAt_card_eq hvt v w).ge
    intro C hC
    exact (TC_mem_copiesAt G v C).mp (heq ▸ (TC_mem_copiesAt G w C).mpr hC)

  have TC_neighborFinset_of_three {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3) (v p q r : V)
      (hp : G.Adj v p) (hq : G.Adj v q) (hr : G.Adj v r)
      (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) :
      G.neighborFinset v = {p,q,r} := by
    classical
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hp
      · exact (G.mem_neighborFinset _ _).mpr hq
      · exact (G.mem_neighborFinset _ _).mpr hr
    · have hc : ({p,q,r} : Finset V).card=3 := by simp [hpq,hpr,hqr]
      rw [hc]
      exact (hdeg v).le

  have TC_turnSupport_of_three_pairs {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {v p q r : V}
      (hN : G.neighborFinset v={p,q,r})
      (hpq : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ q∈Set.range C)
      (hpr : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ r∈Set.range C)
      (hqr : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ q∈Set.range C ∧ r∈Set.range C) :
      TC_TurnSupport G v := by
    classical
    intro x y hx hy hxy
    have hx' : x=p ∨ x=q ∨ x=r := by
      have hh := (G.mem_neighborFinset v x).mpr hx
      rw [hN] at hh
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
    have hy' : y=p ∨ y=q ∨ y=r := by
      have hh := (G.mem_neighborFinset v y).mpr hy
      rw [hN] at hh
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
    rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
    · exact False.elim (hxy rfl)
    · exact hpq
    · exact hpr
    · obtain ⟨C,hv,hp,hq⟩ := hpq; exact ⟨C,hv,hq,hp⟩
    · exact False.elim (hxy rfl)
    · exact hqr
    · obtain ⟨C,hv,hp,hr⟩ := hpr; exact ⟨C,hv,hr,hp⟩
    · obtain ⟨C,hv,hq,hr⟩ := hqr; exact ⟨C,hv,hr,hq⟩
    · exact False.elim (hxy rfl)

  have TC_common_neighbor_of_missing_turn {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {v p q r : V}
      (hN : G.neighborFinset v={p,q,r})
      (hpq : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ q∈Set.range C)
      (hpr : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ r∈Set.range C)
      (hn : ¬ TC_TurnSupport G v) :
      ∀ C : (cycleGraph 12).Copy G, v∈Set.range C → p∈Set.range C := by
    classical
    intro C hCv
    by_contra hp
    obtain ⟨i,hi⟩ := hCv
    have hneighbor (j : Fin 12) (hj : (cycleGraph 12).Adj i j) : C j=p ∨ C j=q ∨ C j=r := by
      have hh := (G.mem_neighborFinset v (C j)).mpr (by rw [← hi]; exact C.toHom.map_rel' hj)
      rw [hN] at hh
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
    have hstep : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide
    have hback : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+11) := by decide
    have hnext := hneighbor (i+1) (hstep i)
    have hprev := hneighbor (i+11) (hback i)
    have hne : C (i+1)≠C (i+11) := by
      intro he
      have h : ∀ i : Fin 12, i+1≠i+11 := by decide
      exact h i (C.injective he)
    have hqr : q∈Set.range C ∧ r∈Set.range C := by
      rcases hnext with hnp | hnq | hnr <;> rcases hprev with hpp | hpq | hpr
      all_goals first
        | exact False.elim (hp ⟨i+1,hnp⟩)
        | exact False.elim (hp ⟨i+11,hpp⟩)
        | exact False.elim (hne (hnq.trans hpq.symm))
        | exact False.elim (hne (hnr.trans hpr.symm))
        | exact ⟨⟨i+1,hnq⟩,⟨i+11,hpr⟩⟩
        | exact ⟨⟨i+11,hpq⟩,⟨i+1,hnr⟩⟩
    exact hn (TC_turnSupport_of_three_pairs hN hpq hpr ⟨C,⟨i,hi⟩,hqr⟩)

  /- A clean theta2 gives all neighbor-pair types everywhere. -/
  have TC_turnSupport_of_clean_theta_two {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (htheta : DT_CleanTheta G 2) :
      ∀ v, TC_TurnSupport G v := by
    classical
    obtain ⟨A,B,hmem,heq⟩ := htheta
    intro z
    by_contra hz
    have hbad (v : V) : ¬ TC_TurnSupport G v := by
      intro hv
      obtain ⟨g,hg⟩ := hvt v z
      exact hz (by simpa only [hg] using TC_turnSupport_map g hv)
    have hN0 : G.neighborFinset (A 0)={A 1,A 11,B 11} := by
      apply TC_neighborFinset_of_three hdeg
      · exact A.toHom.map_rel' (by decide)
      · exact A.toHom.map_rel' (by decide)
      · rw [heq 0 (by decide)]; exact B.toHom.map_rel' (by decide)
      · exact fun h => (by decide : (1 : Fin 12)≠11) (A.injective h)
      · rw [heq 1 (by decide)]
        exact fun h => (by decide : (1 : Fin 12)≠11) (B.injective h)
      · intro h
        have hi := (hmem 11).mp ⟨11,h.symm⟩
        omega
    have hN2 : G.neighborFinset (A 2)={A 1,A 3,B 3} := by
      apply TC_neighborFinset_of_three hdeg
      · exact A.toHom.map_rel' (by decide)
      · exact A.toHom.map_rel' (by decide)
      · rw [heq 2 (by decide)]; exact B.toHom.map_rel' (by decide)
      · exact fun h => (by decide : (1 : Fin 12)≠3) (A.injective h)
      · rw [heq 1 (by decide)]
        exact fun h => (by decide : (1 : Fin 12)≠3) (B.injective h)
      · intro h
        have hi := (hmem 3).mp ⟨3,h.symm⟩
        omega
    have hf0 : ∀ C : (cycleGraph 12).Copy G,
        A 0∈Set.range C → A 1∈Set.range C :=
      TC_common_neighbor_of_missing_turn hN0
        ⟨A,⟨0,rfl⟩,⟨1,rfl⟩,⟨11,rfl⟩⟩
        ⟨B,⟨0,(heq 0 (by decide)).symm⟩,⟨1,(heq 1 (by decide)).symm⟩,⟨11,rfl⟩⟩
        (hbad (A 0))
    have hf2 : ∀ C : (cycleGraph 12).Copy G,
        A 2∈Set.range C → A 1∈Set.range C :=
      TC_common_neighbor_of_missing_turn hN2
        ⟨A,⟨2,rfl⟩,⟨1,rfl⟩,⟨3,rfl⟩⟩
        ⟨B,⟨2,(heq 2 (by decide)).symm⟩,⟨1,(heq 1 (by decide)).symm⟩,⟨3,rfl⟩⟩
        (hbad (A 2))
    have hr0 := TC_incidence_reverse hvt hf0
    have hr2 := TC_incidence_reverse hvt hf2
    have hcommon (y : V) (hy : G.Adj (A 0) y)
        (hAy : y∈Set.range A) (hBy : y∈Set.range B) : y=A 1 := by
      obtain ⟨i,hi⟩ := hAy
      have hi2 : i.val≤2 := (hmem i).mp (by rw [hi]; exact hBy)
      have hadj : (cycleGraph 12).Adj 0 i := (NF_copy_adj_iff hmin A 0 i).mp
        (by simpa [hi] using hy)
      have hfinite : ∀ i : Fin 12, (cycleGraph 12).Adj 0 i → i.val≤2 → i=1 := by decide
      exact hi.symm.trans (congrArg A (hfinite i hadj hi2))
    obtain ⟨g,hg⟩ := hvt (A 1) (A 0)
    have hpre (C : (cycleGraph 12).Copy G) (hC : A 0∈Set.range C) :
        A 1∈Set.range (g.symm.toCopy.comp C) := by
      have hh := (TC_range_comp_iso g.symm C (A 0)).mpr hC
      simpa only [← hg,g.symm_apply_apply] using hh
    have htransport (x : V)
        (hx : ∀ C : (cycleGraph 12).Copy G, A 1∈Set.range C → x∈Set.range C)
        (C : (cycleGraph 12).Copy G) (hC : A 0∈Set.range C) : g x∈Set.range C := by
      obtain ⟨i,hi⟩ := hx (g.symm.toCopy.comp C) (hpre C hC)
      exact ⟨i,by simpa using congrArg g hi⟩
    have hG0 : G.Adj (A 0) (g (A 0)) := by
      have hh : G.Adj (g (A 1)) (g (A 0)) := g.toHom.map_rel' (A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 1 0))
      simpa only [hg] using hh
    have hG2 : G.Adj (A 0) (g (A 2)) := by
      have hh : G.Adj (g (A 1)) (g (A 2)) := g.toHom.map_rel' (A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 1 2))
      simpa only [hg] using hh
    have hzero : g (A 0)=A 1 := hcommon _ hG0
      (htransport _ hr0 A ⟨0,rfl⟩)
      (htransport _ hr0 B ⟨0,(heq 0 (by decide)).symm⟩)
    have htwo : g (A 2)=A 1 := hcommon _ hG2
      (htransport _ hr2 A ⟨0,rfl⟩)
      (htransport _ hr2 B ⟨0,(heq 0 (by decide)).symm⟩)
    exact (by decide : (0 : Fin 12)≠2) (A.injective (g.injective (hzero.trans htwo.symm)))

  /- Every ordered nonbacktracking two-edge path lies on a C12. -/
  have TC_all_two_paths_of_clean_theta_two {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (htheta : DT_CleanTheta G 2) :
      ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
        ∃ C : (cycleGraph 12).Copy G, C 0=x ∧ C 1=v ∧ C 2=y := by
    intro x v y hxv hvy hxy
    obtain ⟨C,hv,hx,hy⟩ := TC_turnSupport_of_clean_theta_two G hdeg hvt hmin htheta v
      x y hxv.symm hvy hxy
    obtain ⟨D,h0,h1,h2,_⟩ := TC_align_two_path hmin C hxv hvy hxy hx hv hy
    exact ⟨D,h0,h1,h2⟩

  /- Four distinct C12 supports at every vertex follow from theta2 coverage. -/

  have TC_third_neighbor_not_mem {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (C : (cycleGraph 12).Copy G) {w : V}
      (hw : G.Adj (C 1) w) (h0 : w≠C 0) (h2 : w≠C 2) : w∉Set.range C := by
    rintro ⟨i,hi⟩
    have hadj : (cycleGraph 12).Adj 1 i := (NF_copy_adj_iff hmin C 1 i).mp
      (by simpa [hi] using hw)
    have hfinite : ∀ i : Fin 12, (cycleGraph 12).Adj 1 i → i=0 ∨ i=2 := by decide
    rcases hfinite i hadj with rfl | rfl
    · exact h0 hi.symm
    · exact h2 hi.symm

  have TC_support_ne_map {V : Type} {G : SimpleGraph V} (g : G ≃g G)
      (C D : (cycleGraph 12).Copy G) (hne : Set.range C≠Set.range D) :
      Set.range (g.toCopy.comp C)≠Set.range (g.toCopy.comp D) := by
    intro he
    apply hne
    ext x
    constructor
    · rintro ⟨i,hi⟩
      have hgx : g x∈Set.range (g.toCopy.comp C) := ⟨i,congrArg g hi⟩
      rw [he] at hgx
      obtain ⟨j,hj⟩ := hgx
      exact ⟨j,g.injective hj⟩
    · rintro ⟨i,hi⟩
      have hgx : g x∈Set.range (g.toCopy.comp D) := ⟨i,congrArg g hi⟩
      rw [← he] at hgx
      obtain ⟨j,hj⟩ := hgx
      exact ⟨j,g.injective hj⟩

  /- There are at least four distinct C12 vertex supports through every vertex. -/
  have TC_four_supports_of_clean_theta_two {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v=3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
      (htheta : DT_CleanTheta G 2) :
      ∀ v, ∃ A B C D : (cycleGraph 12).Copy G,
        v∈Set.range A ∧ v∈Set.range B ∧ v∈Set.range C ∧ v∈Set.range D ∧
        Set.range A≠Set.range B ∧ Set.range A≠Set.range C ∧ Set.range A≠Set.range D ∧
        Set.range B≠Set.range C ∧ Set.range B≠Set.range D ∧ Set.range C≠Set.range D := by
    classical
    have hcover := TC_all_two_paths_of_clean_theta_two G hdeg hvt hmin htheta
    obtain ⟨A,B,hmem,heq⟩ := htheta
    have h02 : A 0≠A 2 := fun h => (by decide : (0 : Fin 12)≠2) (A.injective h)
    have hex : ∃ w, G.Adj (A 1) w ∧ w≠A 0 ∧ w≠A 2 := by
      by_contra hn
      have hsub : G.neighborFinset (A 1) ⊆ ({A 0,A 2} : Finset V) := by
        intro w hw
        have hw' : w=A 0 ∨ w=A 2 := by
          by_contra h
          have hh := not_or.mp h
          exact hn ⟨w,(G.mem_neighborFinset _ _).mp hw,hh.1,hh.2⟩
        simpa only [Finset.mem_insert,Finset.mem_singleton] using hw'
      have hle := Finset.card_le_card hsub
      have hc : (G.neighborFinset (A 1)).card=3 := hdeg (A 1)
      have hd : ({A 0,A 2} : Finset V).card=2 := by simp [h02]
      omega
    obtain ⟨w,hw,hw0,hw2⟩ := hex
    have hwA : w∉Set.range A := TC_third_neighbor_not_mem hmin A hw hw0 hw2
    have hwB : w∉Set.range B := TC_third_neighbor_not_mem hmin B
      (by rw [← heq 1 (by decide)]; exact hw)
      (by rw [← heq 0 (by decide)]; exact hw0)
      (by rw [← heq 2 (by decide)]; exact hw2)
    obtain ⟨C,hC0,hC1,hC2⟩ := hcover (A 0) (A 1) w (A.toHom.map_rel' (by decide)) hw hw0.symm
    obtain ⟨D,hD0,hD1,hD2⟩ := hcover (A 2) (A 1) w (A.toHom.map_rel' (by decide)) hw hw2.symm
    have h0D : A 0∉Set.range D := TC_third_neighbor_not_mem hmin D
      (by rw [hD1]; exact A.toHom.map_rel' (by decide))
      (by rw [hD0]; exact h02)
      (by rw [hD2]; exact hw0.symm)
    have hAB : Set.range A≠Set.range B := by
      intro he
      have hh : A 11∈Set.range B := he ▸ (show A 11∈Set.range A from ⟨11,rfl⟩)
      have hh' := (hmem 11).mp hh
      omega
    have hAC : Set.range A≠Set.range C := by intro he; exact hwA (he ▸ (show w∈Set.range C from ⟨2,hC2⟩))
    have hAD : Set.range A≠Set.range D := by intro he; exact hwA (he ▸ (show w∈Set.range D from ⟨2,hD2⟩))
    have hBC : Set.range B≠Set.range C := by intro he; exact hwB (he ▸ (show w∈Set.range C from ⟨2,hC2⟩))
    have hBD : Set.range B≠Set.range D := by intro he; exact hwB (he ▸ (show w∈Set.range D from ⟨2,hD2⟩))
    have hCD : Set.range C≠Set.range D := by
      intro he
      exact h0D (he ▸ (show A 0∈Set.range C from ⟨0,hC0⟩))
    intro v
    obtain ⟨g,hg⟩ := hvt (A 1) v
    refine ⟨g.toCopy.comp A,g.toCopy.comp B,g.toCopy.comp C,g.toCopy.comp D,
      ⟨1,hg⟩,⟨1,?_⟩,⟨1,?_⟩,⟨1,?_⟩,
      TC_support_ne_map g A B hAB,TC_support_ne_map g A C hAC,TC_support_ne_map g A D hAD,
      TC_support_ne_map g B C hBC,TC_support_ne_map g B D hBD,TC_support_ne_map g C D hCD⟩
    · change g (B 1)=v
      rw [← heq 1 (by decide),hg]
    · change g (C 1)=v
      rw [hC1,hg]
    · change g (D 1)=v
      rw [hD1,hg]
  have girth : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length := by
    intro v q hq
    have h3 := hq.three_le_length
    obtain ⟨n,hn⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
    by_contra hlt
    have hcases : q.length=4 ∨ q.length=6 ∨ q.length=8 ∨ q.length=10 := by omega
    rcases hcases with hL | hL | hL | hL
    · exact h4 ((cycleGraph_isContained_iff (by decide : 2<4)).mpr ⟨v,q,hq,hL⟩)
    · exact h6 ((cycleGraph_isContained_iff (by decide : 2<6)).mpr ⟨v,q,hq,hL⟩)
    · exact h8 ((cycleGraph_isContained_iff (by decide : 2<8)).mpr ⟨v,q,hq,hL⟩)
    · exact h10 ((cycleGraph_isContained_iff (by decide : 2<10)).mpr ⟨v,q,hq,hL⟩)
  exact ⟨TC_all_two_paths_of_clean_theta_two G hdeg hvt girth htheta,
    TC_four_supports_of_clean_theta_two G hdeg hvt girth htheta⟩

end ThetaTwoInline


namespace ThetaTripleMissingInline
open SimpleGraph Function
open Fin.NatCast

/- All auxiliary definitions and any finite data are local to this lemma. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 1000000 in
lemma triple_missing_data {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hbip : G.IsBipartite)
    (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (htriple : ∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v∈Set.range c ∧ v∈Set.range d ∧ v∈Set.range e ∧
      Set.range c≠Set.range d ∧ Set.range c≠Set.range e ∧ Set.range d≠Set.range e)
    (hmissing : ¬∀ u v w, G.Adj u v → G.Adj v w → u≠w →
      ∃ c : (cycleGraph 12).Copy G, c 0=u ∧ c 1=v ∧ c 2=w) :
    (∃ a b : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, a i∈Set.range b ↔ i.val≤5) ∧
      (∀ i : Fin 12, i.val≤5 → a i=b i)) ∨ cycleGraph 32 ⊑ G := by
  classical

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

  have NF_step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide

  let NF_forward (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s + (d : Fin 12)) :=
    Nat.rec (motive := fun d => (cycleGraph 12).Walk s (s + (d : Fin 12)))
      (Walk.nil.copy rfl (by simp))
      (fun d p => p.concat (by simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_assoc] using
        (show ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) from by decide) (s + (d : Fin 12))))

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

  /- Finite incidence gives C12 two-path coverage from a clean theta2. -/

  let TC_TurnSupport {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
    ∀ x y, G.Adj v x → G.Adj v y → x ≠ y →
      ∃ C : (cycleGraph 12).Copy G,
        v ∈ Set.range C ∧ x ∈ Set.range C ∧ y ∈ Set.range C

  have TC_range_comp_iso {V : Type} {G : SimpleGraph V}
      (g : G ≃g G) (C : (cycleGraph 12).Copy G) (x : V) :
      g x ∈ Set.range (g.toCopy.comp C) ↔ x ∈ Set.range C := by
    constructor
    · rintro ⟨i,hi⟩; exact ⟨i,g.injective hi⟩
    · rintro ⟨i,hi⟩; exact ⟨i,congrArg g hi⟩

  have TC_turnSupport_map {V : Type} {G : SimpleGraph V}
      (g : G ≃g G) {v : V} (h : TC_TurnSupport G v) : TC_TurnSupport G (g v) := by
    intro x y hx hy hxy
    have hx' : G.Adj v (g.symm x) := by simpa using g.symm.map_rel_iff.mpr hx
    have hy' : G.Adj v (g.symm y) := by simpa using g.symm.map_rel_iff.mpr hy
    obtain ⟨C,hv,hu,hw⟩ := h (g.symm x) (g.symm y) hx' hy'
      (fun he => hxy (g.symm.injective he))
    refine ⟨g.toCopy.comp C,(TC_range_comp_iso g C v).mpr hv,?_,?_⟩
    · simpa using (TC_range_comp_iso g C (g.symm x)).mpr hu
    · simpa using (TC_range_comp_iso g C (g.symm y)).mpr hw

  /- Align a shortest-cycle support along an actual ordered two-edge path. -/
  have TC_align_two_path {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (C : (cycleGraph 12).Copy G) {x v y : V}
      (hxv : G.Adj x v) (hvy : G.Adj v y) (hne : x ≠ y)
      (hx : x ∈ Set.range C) (hv : v ∈ Set.range C) (hy : y ∈ Set.range C) :
      ∃ D : (cycleGraph 12).Copy G, D 0=x ∧ D 1=v ∧ D 2=y ∧
        Set.range D = Set.range C := by
    obtain ⟨i,hi⟩ := hv
    obtain ⟨j,hj⟩ := hx
    obtain ⟨k,hk⟩ := hy
    have hij : (cycleGraph 12).Adj i j := (NF_copy_adj_iff hmin C i j).mp
      (by simpa [hi,hj] using hxv.symm)
    have hik : (cycleGraph 12).Adj i k := (NF_copy_adj_iff hmin C i k).mp
      (by simpa [hi,hk] using hvy)
    have hjk : j≠k := by intro he; apply hne; exact hj.symm.trans ((congrArg C he).trans hk)
    have hfinite : ∀ i j k : Fin 12, (cycleGraph 12).Adj i j →
        (cycleGraph 12).Adj i k → j≠k → ∃ flip : Bool,
        DT_reindex j flip 0=j ∧ DT_reindex j flip 1=i ∧
        DT_reindex j flip 2=k := by decide
    obtain ⟨flip,h0,h1,h2⟩ := hfinite i j k hij hik hjk
    refine ⟨DT_reparam C j flip,?_,?_,?_,DT_range_reparam C j flip⟩
    · change C (DT_reindex j flip 0)=x; rw [h0,hj]
    · change C (DT_reindex j flip 1)=v; rw [h1,hi]
    · change C (DT_reindex j flip 2)=y; rw [h2,hk]

  let TC_copiesAt {V : Type} [Fintype V] (G : SimpleGraph V)
      (v : V) : Finset ((cycleGraph 12).Copy G) := by
    classical
    exact Finset.univ.filter (fun C => v ∈ Set.range C)

  have TC_mem_copiesAt {V : Type} [Fintype V] (G : SimpleGraph V)
      (v : V) (C : (cycleGraph 12).Copy G) : C∈TC_copiesAt G v ↔ v∈Set.range C := by
    classical
    simp [TC_copiesAt]

  let TC_copyEquiv {V : Type} {G : SimpleGraph V} (g : G ≃g G) :
      (cycleGraph 12).Copy G ≃ (cycleGraph 12).Copy G := {
    toFun C := g.toCopy.comp C
    invFun C := g.symm.toCopy.comp C
    left_inv C := by ext i; exact g.symm_apply_apply (C i)
    right_inv C := by ext i; exact g.apply_symm_apply (C i)
  }

  /- Vertex transitivity makes labelled C12 incidence cardinalities uniform. -/
  have TC_copiesAt_card_eq {V : Type} [Fintype V] {G : SimpleGraph V}
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) (v w : V) :
      (TC_copiesAt G v).card = (TC_copiesAt G w).card := by
    classical
    obtain ⟨g,hg⟩ := hvt v w
    have heq : (TC_copiesAt G v).map (TC_copyEquiv g).toEmbedding = TC_copiesAt G w := by
      ext C
      simp only [Finset.mem_map_equiv, TC_mem_copiesAt]
      change v ∈ Set.range (g.symm.toCopy.comp C) ↔ w ∈ Set.range C
      rw [← hg]
      simpa using (TC_range_comp_iso g.symm C (g v))
    rw [← heq,Finset.card_map]

  /- In a finite vertex-transitive graph, universal C12 incidence is symmetric. -/
  have TC_incidence_reverse {V : Type} [Fintype V] {G : SimpleGraph V}
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) {v w : V}
      (h : ∀ C : (cycleGraph 12).Copy G, v∈Set.range C → w∈Set.range C) :
      ∀ C : (cycleGraph 12).Copy G, w∈Set.range C → v∈Set.range C := by
    classical
    have hsub : TC_copiesAt G v ⊆ TC_copiesAt G w := by
      intro C hC
      exact (TC_mem_copiesAt G w C).mpr (h C ((TC_mem_copiesAt G v C).mp hC))
    have heq := Finset.eq_of_subset_of_card_le hsub (TC_copiesAt_card_eq hvt v w).ge
    intro C hC
    exact (TC_mem_copiesAt G v C).mp (heq ▸ (TC_mem_copiesAt G w C).mpr hC)

  have TC_neighborFinset_of_three {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3) (v p q r : V)
      (hp : G.Adj v p) (hq : G.Adj v q) (hr : G.Adj v r)
      (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) :
      G.neighborFinset v = {p,q,r} := by
    classical
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hp
      · exact (G.mem_neighborFinset _ _).mpr hq
      · exact (G.mem_neighborFinset _ _).mpr hr
    · have hc : ({p,q,r} : Finset V).card=3 := by simp [hpq,hpr,hqr]
      rw [hc]
      exact (hdeg v).le

  have TC_turnSupport_of_three_pairs {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {v p q r : V}
      (hN : G.neighborFinset v={p,q,r})
      (hpq : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ q∈Set.range C)
      (hpr : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ r∈Set.range C)
      (hqr : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ q∈Set.range C ∧ r∈Set.range C) :
      TC_TurnSupport G v := by
    classical
    intro x y hx hy hxy
    have hx' : x=p ∨ x=q ∨ x=r := by
      have hh := (G.mem_neighborFinset v x).mpr hx
      rw [hN] at hh
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
    have hy' : y=p ∨ y=q ∨ y=r := by
      have hh := (G.mem_neighborFinset v y).mpr hy
      rw [hN] at hh
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
    rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
    · exact False.elim (hxy rfl)
    · exact hpq
    · exact hpr
    · obtain ⟨C,hv,hp,hq⟩ := hpq; exact ⟨C,hv,hq,hp⟩
    · exact False.elim (hxy rfl)
    · exact hqr
    · obtain ⟨C,hv,hp,hr⟩ := hpr; exact ⟨C,hv,hr,hp⟩
    · obtain ⟨C,hv,hq,hr⟩ := hqr; exact ⟨C,hv,hr,hq⟩
    · exact False.elim (hxy rfl)

  have TC_common_neighbor_of_missing_turn {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {v p q r : V}
      (hN : G.neighborFinset v={p,q,r})
      (hpq : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ q∈Set.range C)
      (hpr : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ r∈Set.range C)
      (hn : ¬ TC_TurnSupport G v) :
      ∀ C : (cycleGraph 12).Copy G, v∈Set.range C → p∈Set.range C := by
    classical
    intro C hCv
    by_contra hp
    obtain ⟨i,hi⟩ := hCv
    have hneighbor (j : Fin 12) (hj : (cycleGraph 12).Adj i j) : C j=p ∨ C j=q ∨ C j=r := by
      have hh := (G.mem_neighborFinset v (C j)).mpr (by rw [← hi]; exact C.toHom.map_rel' hj)
      rw [hN] at hh
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
    have hstep : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide
    have hback : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+11) := by decide
    have hnext := hneighbor (i+1) (hstep i)
    have hprev := hneighbor (i+11) (hback i)
    have hne : C (i+1)≠C (i+11) := by
      intro he
      have h : ∀ i : Fin 12, i+1≠i+11 := by decide
      exact h i (C.injective he)
    have hqr : q∈Set.range C ∧ r∈Set.range C := by
      rcases hnext with hnp | hnq | hnr <;> rcases hprev with hpp | hpq | hpr
      all_goals first
        | exact False.elim (hp ⟨i+1,hnp⟩)
        | exact False.elim (hp ⟨i+11,hpp⟩)
        | exact False.elim (hne (hnq.trans hpq.symm))
        | exact False.elim (hne (hnr.trans hpr.symm))
        | exact ⟨⟨i+1,hnq⟩,⟨i+11,hpr⟩⟩
        | exact ⟨⟨i+11,hpq⟩,⟨i+1,hnr⟩⟩
    exact hn (TC_turnSupport_of_three_pairs hN hpq hpr ⟨C,⟨i,hi⟩,hqr⟩)




  have DA_step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide

  let DA_forward (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s + (d : Fin 12)) :=
    Nat.rec (motive := fun d => (cycleGraph 12).Walk s (s + (d : Fin 12)))
      (Walk.nil.copy rfl (by simp))
      (fun d p => p.concat (by simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_assoc] using
        (show ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) from by decide) (s + (d : Fin 12))))

  have DA_forward_length (s : Fin 12) (d : Nat) : (DA_forward s d).length = d := by
    induction d with
    | zero => simp [DA_forward]
    | succ d ih => simp [DA_forward, ih]

  have DA_arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
  have DA_short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide

  have DA_exists_short_base_walk (i j : Fin 12) :
      ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
    rcases DA_short_direction i j with hf | hr
    · exact ⟨(DA_forward i (j - i).val).copy rfl (DA_arc_ends i j), by simpa [DA_forward_length] using hf⟩
    · exact ⟨((DA_forward j (i - j).val).copy rfl (DA_arc_ends j i)).reverse, by simpa [DA_forward_length] using hr⟩

  /- Every two vertices on a dodecagon admit a walk of at most six edges
  which remains inside that dodecagon. -/
  have DA_exists_short_walk {V : Type} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
      {x y : V} (hx : x ∈ Set.range c) (hy : y ∈ Set.range c) :
      ∃ p : G.Walk x y, p.length ≤ 6 ∧ ∀ v ∈ p.support, v ∈ Set.range c := by
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    obtain ⟨p, hp⟩ := DA_exists_short_base_walk i j
    refine ⟨p.map c.toHom, by simpa using hp, ?_⟩
    intro v hv
    simp only [Walk.support_map, List.mem_map] at hv
    obtain ⟨k, _, rfl⟩ := hv
    exact ⟨k, rfl⟩


  /- A detour avoiding an edge gives a cycle through that edge, without adding
  vertices or increasing the detour length. -/
  have SD_cycle_through_edge_of_detour {V : Type} {G : SimpleGraph V}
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

  /- In a bipartite graph of girth at least twelve, a detour of at most twelve
  edges forces a dodecagon through the avoided edge. -/
  have SD_cycle12_through_edge_of_short_detour {V : Type} {G : SimpleGraph V}
      (hbip : G.IsBipartite)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      {x y : V} (hxy : G.Adj x y) (p : G.Walk y x)
      (hlen : p.length ≤ 12) (havoid : s(x,y) ∉ p.edges) :
      ∃ q : G.Walk x x, q.IsCycle ∧ q.length = 12 ∧
        s(x,y) ∈ q.edges ∧ (∀ v ∈ q.support, v ∈ x :: p.support) := by
    obtain ⟨q, hq, hlenq, he, hs⟩ := SD_cycle_through_edge_of_detour hxy p havoid
    have hlo := hmin x q hq
    have hp := two_colorable_iff_forall_loop_even.mp hbip x q
    obtain ⟨n, hn⟩ := hp
    exact ⟨q, hq, by omega, he, hs⟩


  /- A closed dodecagon walk gives a graph copy with exactly the same support. -/
  have DS_exists_copy_of_cycle12 {V : Type} {G : SimpleGraph V} {x : V}
      (p : G.Walk x x) (hp : p.IsCycle) (hlen : p.length = 12) :
      ∃ c : (cycleGraph 12).Copy G, Set.range c = {v | v ∈ p.support} := by
    let f : Fin 12 → V := fun i => p.getVert i.val
    have hinj : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      exact hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) hij
    have hadj : ∀ i : Fin 12, G.Adj (f i) (f (i + 1)) := by
      intro i
      dsimp [f]
      by_cases hsmall : i.val + 1 < 12
      · rw [Fin.val_add_one_of_lt' hsmall]
        exact p.adj_getVert_succ (by omega)
      · have hlast : i.val = 11 := by omega
        have hzero : (i + 1).val = 0 := by
          rw [Fin.val_add, Fin.val_one, hlast]
        rw [hzero]
        have he := p.adj_getVert_succ (by omega : i.val < p.length)
        have hend : p.getVert (i.val + 1) = p.getVert 0 := by
          rw [show i.val + 1 = p.length by omega, Walk.getVert_length, Walk.getVert_zero]
        rwa [hend] at he
    let c : (cycleGraph 12).Copy G := {
      toHom := {
        toFun := f
        map_rel' := by
          intro i j hij
          rw [cycleGraph_adj] at hij
          rcases hij with hij | hij
          · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp hij
            rw [heq]
            exact (hadj j).symm
          · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp hij
            rw [heq]
            exact hadj i
      }
      injective' := hinj
    }
    refine ⟨c, ?_⟩
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact p.getVert_mem_support i.val
    · intro hv
      obtain ⟨i, hi, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      by_cases hilast : i = 12
      · refine ⟨0, ?_⟩
        change p.getVert 0 = v
        rw [hilast, ← hlen, Walk.getVert_length] at hi
        simpa only [Walk.getVert_zero] using hi
      · exact ⟨⟨i, by omega⟩, hi⟩


  let CC_Region : Type := Fin 12 ⊕ (Fin 10 ⊕ Fin 10)

  let CC_inner (i : Fin 10) : Fin 12 := ⟨i.val + 2, by omega⟩
  have CC_inner_injective : Injective CC_inner := by decide
  have CC_inner_ne_attachment : ∀ i, CC_inner i ≠ 0 ∧ CC_inner i ≠ 1 := by decide

  let CC_vertex {V : Type} {G : SimpleGraph V}
      (c a b : (cycleGraph 12).Copy G) : CC_Region → V
    | .inl i => c i
    | .inr (.inl i) => a (CC_inner i)
    | .inr (.inr i) => b (CC_inner i)

  have CC_vertex_injective {V : Type} {G : SimpleGraph V}
      (c a b : (cycleGraph 12).Copy G)
      (hac : ∀ i j, a i = c j → i = 0 ∨ i = 1)
      (hbc : ∀ i j, b i = c j → i = 0 ∨ i = 1)
      (hab : ∀ i j, a i ≠ b j) : Injective (CC_vertex c a b) := by
    intro r s h
    cases r with
    | inl i =>
      cases s with
      | inl j => exact congrArg Sum.inl (c.injective h)
      | inr s =>
        cases s with
        | inl j =>
          exfalso
          rcases hac _ _ h.symm with hj | hj
          · exact (CC_inner_ne_attachment j).1 hj
          · exact (CC_inner_ne_attachment j).2 hj
        | inr j =>
          exfalso
          rcases hbc _ _ h.symm with hj | hj
          · exact (CC_inner_ne_attachment j).1 hj
          · exact (CC_inner_ne_attachment j).2 hj
    | inr r =>
      cases r with
      | inl i =>
        cases s with
        | inl j =>
          exfalso
          rcases hac _ _ h with hi | hi
          · exact (CC_inner_ne_attachment i).1 hi
          · exact (CC_inner_ne_attachment i).2 hi
        | inr s =>
          cases s with
          | inl j =>
            exact congrArg (fun k => Sum.inr (Sum.inl k))
              (CC_inner_injective (a.injective h))
          | inr j => exact False.elim (hab _ _ h)
      | inr i =>
        cases s with
        | inl j =>
          exfalso
          rcases hbc _ _ h with hi | hi
          · exact (CC_inner_ne_attachment i).1 hi
          · exact (CC_inner_ne_attachment i).2 hi
        | inr s =>
          cases s with
          | inl j => exact False.elim (hab _ _ h.symm)
          | inr j =>
            exact congrArg (fun k => Sum.inr (Sum.inr k))
              (CC_inner_injective (b.injective h))

  -- Central cycle vertices 0,1 are the first shared edge, and 2,3 the second.
  -- The outside faces are traversed in reverse along their other eleven edges.
  let CC_order : Fin 32 → CC_Region :=
    ![.inl 0, .inr (.inl 9), .inr (.inl 8), .inr (.inl 7), .inr (.inl 6),
      .inr (.inl 5), .inr (.inl 4), .inr (.inl 3), .inr (.inl 2), .inr (.inl 1),
      .inr (.inl 0), .inl 1, .inl 2, .inr (.inr 9), .inr (.inr 8), .inr (.inr 7),
      .inr (.inr 6), .inr (.inr 5), .inr (.inr 4), .inr (.inr 3), .inr (.inr 2),
      .inr (.inr 1), .inr (.inr 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7,
      .inl 8, .inl 9, .inl 10, .inl 11]

  set_option maxRecDepth 100000 in
  have CC_order_injective : Injective CC_order := by decide

  /- Three dodecagons forming a clean chain give a C32. No girth, transitivity,
  or coloring hypothesis is needed once these exact intersection data are known. -/
  have CC_cycle32_of_clean_chain {V : Type} {G : SimpleGraph V}
      (c a b : (cycleGraph 12).Copy G)
      (ha0 : a 0 = c 0) (ha1 : a 1 = c 1)
      (hb0 : b 0 = c 2) (hb1 : b 1 = c 3)
      (hac : ∀ i j, a i = c j → i = 0 ∨ i = 1)
      (hbc : ∀ i j, b i = c j → i = 0 ∨ i = 1)
      (hab : ∀ i j, a i ≠ b j) : cycleGraph 32 ⊑ G := by
    let f : Fin 32 → V := fun i => CC_vertex c a b (CC_order i)
    have hinj : Injective f := (CC_vertex_injective c a b hac hbc hab).comp CC_order_injective
    have hadj : ∀ i : Fin 32, G.Adj (f i) (f (i + 1)) := by
      intro i
      fin_cases i
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (0 : Fin 12) 11)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (11 : Fin 12) 10)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (10 : Fin 12) 9)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (9 : Fin 12) 8)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (8 : Fin 12) 7)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (7 : Fin 12) 6)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (6 : Fin 12) 5)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (5 : Fin 12) 4)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (4 : Fin 12) 3)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (3 : Fin 12) 2)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (2 : Fin 12) 1)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (1 : Fin 12) 2)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (0 : Fin 12) 11)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (11 : Fin 12) 10)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (10 : Fin 12) 9)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (9 : Fin 12) 8)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (8 : Fin 12) 7)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (7 : Fin 12) 6)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (6 : Fin 12) 5)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (5 : Fin 12) 4)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (4 : Fin 12) 3)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (3 : Fin 12) 2)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (2 : Fin 12) 1)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (3 : Fin 12) 4)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (4 : Fin 12) 5)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (5 : Fin 12) 6)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (6 : Fin 12) 7)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (7 : Fin 12) 8)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (8 : Fin 12) 9)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (9 : Fin 12) 10)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (10 : Fin 12) 11)
      · simpa [f, CC_order, CC_vertex, CC_inner, ha0, ha1, hb0, hb1] using
          c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (11 : Fin 12) 0)
    refine ⟨{
      toHom := { toFun := f, map_rel' := ?_ }
      injective' := hinj
    }⟩
    intro i j hij
    rw [cycleGraph_adj] at hij
    rcases hij with hij | hij
    · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp hij
      rw [heq]
      exact (hadj j).symm
    · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp hij
      rw [heq]
      exact hadj i

  /- A missing shortest-cycle turn yields a canonical matching when a clean
  theta3 supplies two distinct turn types at every vertex. -/

  let TM_Universal {V : Type} (G : SimpleGraph V) (v w : V) : Prop :=
    G.Adj v w ∧ ∀ C : (cycleGraph 12).Copy G, v ∈ Set.range C → w ∈ Set.range C

  let TM_HasMate {V : Type} (G : SimpleGraph V) : Prop :=
    ∀ v, ∃! w, TM_Universal G v w

  have TM_range_comp_iso {V : Type} {G : SimpleGraph V}
      (g : G ≃g G) (C : (cycleGraph 12).Copy G) (x : V) :
      g x ∈ Set.range (g.toCopy.comp C) ↔ x ∈ Set.range C := by
    constructor
    · rintro ⟨i,hi⟩; exact ⟨i,g.injective hi⟩
    · rintro ⟨i,hi⟩; exact ⟨i,congrArg g hi⟩

  have TM_universal_map {V : Type} {G : SimpleGraph V}
      (g : G ≃g G) {v w : V} (h : TM_Universal G v w) :
      TM_Universal G (g v) (g w) := by
    refine ⟨g.toHom.map_rel' h.1, ?_⟩
    intro C hC
    have hv : v ∈ Set.range (g.symm.toCopy.comp C) := by
      simpa using (TM_range_comp_iso g.symm C (g v)).mpr hC
    obtain ⟨i,hi⟩ := h.2 _ hv
    exact ⟨i,by simpa using congrArg g hi⟩

  have TM_hasMate_of_clean_theta_three_missing {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v = 3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (htheta : DT_CleanTheta G 3)
      (hbad : ∃ v, ¬ TC_TurnSupport G v) : TM_HasMate G := by
    classical
    obtain ⟨A,B,hmem,heq⟩ := htheta
    obtain ⟨z,hz⟩ := hbad
    have hbad0 : ¬ TC_TurnSupport G (A 0) := by
      intro h
      obtain ⟨g,hg⟩ := hvt (A 0) z
      exact hz (by simpa only [hg] using TC_turnSupport_map g h)
    have hA11B : A 11 ∉ Set.range B := by
      intro h
      have := (hmem 11).mp h
      omega
    have hB11A : B 11 ∉ Set.range A := by
      rintro ⟨i,hi⟩
      have hi3 := (hmem i).mp ⟨11,hi.symm⟩
      have hi11 : i=11 := B.injective ((heq i hi3).symm.trans hi)
      subst i
      omega
    have hN : G.neighborFinset (A 0)={A 1,A 11,B 11} := by
      apply TC_neighborFinset_of_three hdeg
      · exact A.toHom.map_rel' (by decide)
      · exact A.toHom.map_rel' (by decide)
      · rw [heq 0 (by decide)]; exact B.toHom.map_rel' (by decide)
      · exact fun h => (by decide : (1 : Fin 12)≠11) (A.injective h)
      · rw [heq 1 (by decide)]
        exact fun h => (by decide : (1 : Fin 12)≠11) (B.injective h)
      · exact fun h => hA11B ⟨11,h.symm⟩
    have hp : TM_Universal G (A 0) (A 1) := by
      refine ⟨A.toHom.map_rel' (by decide), ?_⟩
      exact TC_common_neighbor_of_missing_turn hN
        ⟨A,⟨0,rfl⟩,⟨1,rfl⟩,⟨11,rfl⟩⟩
        ⟨B,⟨0,(heq 0 (by decide)).symm⟩,⟨1,(heq 1 (by decide)).symm⟩,⟨11,rfl⟩⟩ hbad0
    have huniq : ∀ w, TM_Universal G (A 0) w → w=A 1 := by
      intro w hw
      have hwA := hw.2 A ⟨0,rfl⟩
      have hwB := hw.2 B ⟨0,(heq 0 (by decide)).symm⟩
      have hwN := (G.mem_neighborFinset _ _).mpr hw.1
      rw [hN] at hwN
      simp only [Finset.mem_insert,Finset.mem_singleton] at hwN
      rcases hwN with h | h | h
      · exact h
      · exact False.elim (hA11B (h ▸ hwB))
      · exact False.elim (hB11A (h ▸ hwA))
    intro v
    obtain ⟨g,hg⟩ := hvt (A 0) v
    refine ⟨g (A 1), by simpa only [hg] using TM_universal_map g hp, ?_⟩
    intro w hw
    have hw' : TM_Universal G (A 0) (g.symm w) := by
      have hh := TM_universal_map g.symm hw
      simpa only [←hg,g.symm_apply_apply] using hh
    have he := congrArg g (huniq _ hw')
    simpa using he

  let TM_mate {V : Type} {G : SimpleGraph V} (hm : TM_HasMate G) (v : V) : V :=
    Classical.choose (hm v)

  have TM_mate_spec {V : Type} {G : SimpleGraph V} (hm : TM_HasMate G) (v : V) :
      TM_Universal G v (TM_mate hm v) := (Classical.choose_spec (hm v)).1

  have TM_mate_eq_of_universal {V : Type} {G : SimpleGraph V} (hm : TM_HasMate G)
      {v w : V} (h : TM_Universal G v w) : TM_mate hm v=w :=
    ((Classical.choose_spec (hm v)).2 w h).symm

  have TM_universal_reverse {V : Type} [Fintype V] {G : SimpleGraph V}
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) {v w : V}
      (h : TM_Universal G v w) : TM_Universal G w v :=
    ⟨h.1.symm,TC_incidence_reverse hvt h.2⟩

  have TM_mate_involution {V : Type} [Fintype V] {G : SimpleGraph V}
      (hm : TM_HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) (v : V) :
      TM_mate hm (TM_mate hm v)=v := TM_mate_eq_of_universal hm (TM_universal_reverse hvt (TM_mate_spec hm v))

  have TM_mate_adj {V : Type} {G : SimpleGraph V} (hm : TM_HasMate G) (v : V) :
      G.Adj v (TM_mate hm v) := (TM_mate_spec hm v).1

  have TM_mate_mem {V : Type} {G : SimpleGraph V} (hm : TM_HasMate G)
      (C : (cycleGraph 12).Copy G) {v : V} (hv : v ∈ Set.range C) :
      TM_mate hm v ∈ Set.range C := (TM_mate_spec hm v).2 C hv

  have TM_mate_ne {V : Type} {G : SimpleGraph V} (hm : TM_HasMate G) (v : V) :
      v ≠ TM_mate hm v := (TM_mate_adj hm v).ne

  have TM_mate_on_cycle {V : Type} {G : SimpleGraph V} (hm : TM_HasMate G)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (C : (cycleGraph 12).Copy G) (i : Fin 12) :
      TM_mate hm (C i)=C (i+1) ∨ TM_mate hm (C i)=C (i+11) := by
    obtain ⟨j,hj⟩ := TM_mate_mem hm C (show C i ∈ Set.range C from ⟨i,rfl⟩)
    have hadj : (cycleGraph 12).Adj i j := (NF_copy_adj_iff hmin C i j).mp
      (by rw [hj]; exact TM_mate_adj hm (C i))
    have hf : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → j=i+1 ∨ j=i+11 := by decide
    rcases hf i j hadj with h | h
    · exact Or.inl (hj.symm.trans (congrArg C h))
    · exact Or.inr (hj.symm.trans (congrArg C h))

  have TM_mate_forward_iff {V : Type} [Fintype V] {G : SimpleGraph V}
      (hm : TM_HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (C : (cycleGraph 12).Copy G) (i : Fin 12) :
      (TM_mate hm (C (i+1))=C ((i+1)+1)) ↔ ¬ TM_mate hm (C i)=C (i+1) := by
    have hback : ∀ i : Fin 12, (i+1)+11=i := by decide
    have hne : ∀ i : Fin 12, i≠(i+1)+1 := by decide
    constructor
    · intro h hp
      have hr : TM_mate hm (C (i+1))=C i := by rw [← hp,TM_mate_involution hm hvt]
      exact hne i (C.injective (hr.symm.trans h))
    · intro hn
      rcases TM_mate_on_cycle hm hmin C (i+1) with h | h
      · exact h
      · rw [hback] at h
        have hr : TM_mate hm (C i)=C (i+1) := by rw [←h,TM_mate_involution hm hvt]
        exact False.elim (hn hr)

  /- Geometric consequences of the canonical matching and absence of theta5. -/

  have TG_aligned_overlap_odd {V : Type} [Fintype V] {G : SimpleGraph V}
      (hm : TM_HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (A B : (cycleGraph 12).Copy G) (l : Fin 7) (hl : 1≤l.val)
      (hmem : ∀ i : Fin 12, A i∈Set.range B ↔ i.val≤l.val) :
      l.val=1 ∨ l.val=3 ∨ l.val=5 := by
    have hM0 : TM_mate hm (A 0)=A 1 := by
      rcases TM_mate_on_cycle hm hmin A 0 with h | h
      · exact h
      · have hx := TM_mate_mem hm B ((hmem 0).mpr (by omega))
        rw [h] at hx
        have := (hmem 11).mp hx
        have := l.isLt
        omega
    let k : Fin 12 := ⟨l.val,by have := l.isLt; omega⟩
    have hEnd : TM_mate hm (A k)=A (k+11) := by
      rcases TM_mate_on_cycle hm hmin A k with h | h
      · have hx := TM_mate_mem hm B ((hmem k).mpr (by simp [k]))
        rw [h] at hx
        have hh := (hmem (k+1)).mp hx
        have hk1 : (k+1).val=l.val+1 := by
          rw [Fin.val_add_one_of_lt' (by dsimp [k]; have := l.isLt; omega)]
        rw [hk1] at hh
        omega
      · exact h
    have hM1 : ¬TM_mate hm (A 1)=A 2 := by
      intro h
      exact (TM_mate_forward_iff hm hvt hmin A 0).mp h hM0
    have hM2 : TM_mate hm (A 2)=A 3 := (TM_mate_forward_iff hm hvt hmin A 1).mpr hM1
    have hM3 : ¬TM_mate hm (A 3)=A 4 := by
      intro h
      exact (TM_mate_forward_iff hm hvt hmin A 2).mp h hM2
    have hM4 : TM_mate hm (A 4)=A 5 := (TM_mate_forward_iff hm hvt hmin A 3).mpr hM3
    have hM5 : ¬TM_mate hm (A 5)=A 6 := by
      intro h
      exact (TM_mate_forward_iff hm hvt hmin A 4).mp h hM4
    have hM6 : TM_mate hm (A 6)=A 7 := (TM_mate_forward_iff hm hvt hmin A 5).mpr hM5
    fin_cases l
    · change 1≤0 at hl
      omega
    · exact Or.inl rfl
    · have hh : TM_mate hm (A 2)=A 1 := by simpa [k] using hEnd
      exact False.elim ((by decide : (3 : Fin 12)≠1) (A.injective (hM2.symm.trans hh)))
    · exact Or.inr (Or.inl rfl)
    · have hh : TM_mate hm (A 4)=A 3 := by simpa [k] using hEnd
      exact False.elim ((by decide : (5 : Fin 12)≠3) (A.injective (hM4.symm.trans hh)))
    · exact Or.inr (Or.inr rfl)
    · have hh : TM_mate hm (A 6)=A 5 := by simpa [k] using hEnd
      exact False.elim ((by decide : (7 : Fin 12)≠5) (A.injective (hM6.symm.trans hh)))

  have TG_small_intersection_pattern {V : Type} [Fintype V] {G : SimpleGraph V}
      [DecidableRel G.Adj] (hm : TM_HasMate G)
      (hdeg : ∀ v, G.degree v≤3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (hno5 : ¬DT_CleanTheta G 5)
      (C D : (cycleGraph 12).Copy G) (hne : Set.range C≠Set.range D)
      (hmeet : ∃ i, C i∈Set.range D) :
      ∃ s : Fin 12, ∀ i : Fin 12, C i∈Set.range D → (i-s).val≤3 := by
    obtain ⟨s,l,hl,hpat⟩ := CI_intersection_interval hdeg hmin C D hne hmeet
    obtain ⟨A,B,_,_,hmem,heq⟩ := DT_align_interval hmin C D s l hl hpat
    have hodd := TG_aligned_overlap_odd hm hvt hmin A B l hl hmem
    have hle : l.val≤3 := by
      rcases hodd with h | h | h
      · omega
      · omega
      · apply False.elim
        apply hno5
        exact ⟨A,B,by simpa only [h] using hmem,by simpa only [h] using heq⟩
    exact ⟨s,fun i hi => (hpat i).mp hi |>.trans hle⟩

  have TG_intersection_cover_four {V : Type} [Fintype V] {G : SimpleGraph V}
      [DecidableRel G.Adj] (hm : TM_HasMate G)
      (hdeg : ∀ v, G.degree v≤3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (hno5 : ¬DT_CleanTheta G 5)
      (C D : (cycleGraph 12).Copy G) (hne : Set.range C≠Set.range D)
      (hmeet : ∃ i, C i∈Set.range D) :
      ∃ S : Finset V, S.card≤4 ∧
        ∀ v, v∈Set.range C → v∈Set.range D → v∈S := by
    classical
    obtain ⟨s,hs⟩ := TG_small_intersection_pattern hm hdeg hvt hmin hno5 C D hne hmeet
    let I : Finset (Fin 12) := Finset.univ.filter (fun i => (i-s).val≤3)
    have hI : I.card=4 := by
      have hf : ∀ s : Fin 12, (Finset.univ.filter (fun i : Fin 12 => (i-s).val≤3)).card=4 := by decide
      exact hf s
    refine ⟨I.image C,?_,?_⟩
    · calc
        _ ≤ I.card := Finset.card_image_le
        _ = 4 := hI
    · rintro v ⟨i,rfl⟩ hvD
      exact Finset.mem_image.mpr ⟨i,by simp only [I,Finset.mem_filter,Finset.mem_univ,true_and]; exact hs i hvD,rfl⟩

  have TG_five_common_force_equal {V : Type} [Fintype V] {G : SimpleGraph V}
      [DecidableRel G.Adj] (hm : TM_HasMate G)
      (hdeg : ∀ v, G.degree v≤3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (hno5 : ¬DT_CleanTheta G 5)
      (C D : (cycleGraph 12).Copy G)
      (h : ∀ i : Fin 5, C (10+(i : Fin 12))∈Set.range D) : Set.range C=Set.range D := by
    by_contra hne
    obtain ⟨s,hs⟩ := TG_small_intersection_pattern hm hdeg hvt hmin hno5 C D hne ⟨10,h 0⟩
    have hf : ∀ s : Fin 12, ¬∀ i : Fin 5, (10+(i : Fin 12)-s).val≤3 := by decide
    exact hf s (fun i => hs _ (h i))

  /- A matching-edge cell contains at most one distinct C12 support. -/
  have TG_cell_unique {V : Type} [Fintype V] {G : SimpleGraph V}
      [DecidableRel G.Adj] (hm : TM_HasMate G)
      (hdeg : ∀ v, G.degree v≤3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
      (hno5 : ¬DT_CleanTheta G 5)
      (C D : (cycleGraph 12).Copy G) (hM : TM_mate hm (C 0)=C 1)
      (h0 : C 0∈Set.range D) (h1 : C 1∈Set.range D)
      (h11 : C 11∈Set.range D) (h2 : C 2∈Set.range D) :
      Set.range C=Set.range D := by
    have hM11 : TM_mate hm (C 11)=C 10 := by
      rcases TM_mate_on_cycle hm hmin C 11 with h | h
      · have hh : TM_mate hm (C 11)=C 0 := h
        have hr : TM_mate hm (C 0)=C 11 := by rw [← hh,TM_mate_involution hm hvt]
        exact False.elim ((by decide : (1 : Fin 12)≠11) (C.injective (hM.symm.trans hr)))
      · exact h
    have h10 : C 10∈Set.range D := by simpa only [hM11] using TM_mate_mem hm D h11
    apply TG_five_common_force_equal hm hdeg hvt hmin hno5 C D
    intro i
    fin_cases i
    · exact h10
    · exact h11
    · exact h0
    · exact h1
    · exact h2

  have TG_edge_intersection_of_divergence {V : Type} [Fintype V] {G : SimpleGraph V}
      [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v≤3)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
      (C D : (cycleGraph 12).Copy G) (h0 : C 0∈Set.range D) (h1 : C 1∈Set.range D)
      (hn11 : C 11∉Set.range D) (hn2 : C 2∉Set.range D) :
      ∀ i : Fin 12, C i∈Set.range D ↔ i=0 ∨ i=1 := by
    have hne : Set.range C≠Set.range D := by
      intro h
      exact hn11 (h ▸ (show C 11∈Set.range C from ⟨11,rfl⟩))
    obtain ⟨s,l,hl,hpat⟩ := CI_intersection_interval hdeg hmin C D hne ⟨0,h0⟩
    have hf : ∀ s : Fin 12, ∀ l : Fin 7, 1≤l.val →
        (0-s).val≤l.val → (1-s).val≤l.val →
        ¬(11-s).val≤l.val → ¬(2-s).val≤l.val →
        ∀ i : Fin 12, (i-s).val≤l.val ↔ i=0 ∨ i=1 := by decide
    intro i
    rw [hpat i]
    exact hf s l hl ((hpat 0).mp h0) ((hpat 1).mp h1)
      (fun h => hn11 ((hpat 11).mpr h)) (fun h => hn2 ((hpat 2).mpr h)) i

  have TG_outer_disjoint {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      (hm : TM_HasMate G) (hdeg : ∀ v, G.degree v≤3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
      (hbip : G.IsBipartite) (hno5 : ¬DT_CleanTheta G 5)
      (a b : (cycleGraph 12).Copy G) {x y : V}
      (hx : x∈Set.range a) (hy : y∈Set.range b) (hxy : G.Adj x y)
      (hyNotA : y∉Set.range a) (hxNotB : x∉Set.range b) :
      Disjoint (Set.range a) (Set.range b) := by
    classical
    apply Set.disjoint_left.mpr
    intro w hwa hwb
    obtain ⟨pa,hpaLen,hpaS⟩ := DA_exists_short_walk a hx hwa
    obtain ⟨pb,hpbLen,hpbS⟩ := DA_exists_short_walk b hy hwb
    have hpaAvoid : s(x,y)∉pa.edges := by
      intro he
      exact hyNotA (hpaS y (pa.snd_mem_support_of_mem_edges he))
    have hpbAvoid : s(x,y)∉pb.edges := by
      intro he
      exact hxNotB (hpbS x (pb.fst_mem_support_of_mem_edges he))
    let p : G.Walk y x := pb.append pa.reverse
    have hpLen : p.length≤12 := by
      simp only [p,Walk.length_append,Walk.length_reverse]
      omega
    have hpAvoid : s(x,y)∉p.edges := by
      simp only [p,Walk.edges_append,Walk.edges_reverse,List.mem_append,List.mem_reverse]
      exact not_or.mpr ⟨hpbAvoid,hpaAvoid⟩
    have hpS : ∀ v∈p.support, v∈Set.range a ∨ v∈Set.range b := by
      intro v hv
      simp only [p,Walk.support_append,Walk.support_reverse,List.mem_append] at hv
      rcases hv with hv | hv
      · exact Or.inr (hpbS v hv)
      · exact Or.inl (hpaS v (List.mem_reverse.mp (List.mem_of_mem_tail hv)))
    obtain ⟨q,hq,hqLen,hqEdge,hqS⟩ :=
      SD_cycle12_through_edge_of_short_detour hbip hmin hxy p hpLen hpAvoid
    obtain ⟨Q,hQRange⟩ := DS_exists_copy_of_cycle12 q hq hqLen
    have hxQ : x∈Set.range Q := by rw [hQRange]; exact q.start_mem_support
    have hyQ : y∈Set.range Q := by rw [hQRange]; exact q.snd_mem_support_of_mem_edges hqEdge
    have hQA : Set.range Q≠Set.range a := by intro he; exact hyNotA (he ▸ hyQ)
    have hQB : Set.range Q≠Set.range b := by intro he; exact hxNotB (he ▸ hxQ)
    obtain ⟨S,hS,hScover⟩ := TG_intersection_cover_four hm hdeg hvt hmin hno5 Q a hQA
      (by obtain ⟨i,hi⟩ := hxQ; exact ⟨i,by rw [hi]; exact hx⟩)
    obtain ⟨T,hT,hTcover⟩ := TG_intersection_cover_four hm hdeg hvt hmin hno5 Q b hQB
      (by obtain ⟨i,hi⟩ := hyQ; exact ⟨i,by rw [hi]; exact hy⟩)
    have hCover : ∀ z, z∈Set.range Q → z∈Set.range a ∨ z∈Set.range b := by
      intro z hz
      have hzS : z∈q.support := by rwa [hQRange] at hz
      have hh := hqS z hzS
      simp only [List.mem_cons] at hh
      rcases hh with hzEq | hzP
      · exact Or.inl (by simpa only [hzEq] using hx)
      · exact hpS z hzP
    have hSub : Finset.univ.image Q ⊆ S∪T := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      have hiQ : Q i∈Set.range Q := ⟨i,rfl⟩
      apply Finset.mem_union.mpr
      rcases hCover (Q i) hiQ with hiA | hiB
      · exact Or.inl (hScover _ hiQ hiA)
      · exact Or.inr (hTcover _ hiQ hiB)
    have hCard : (Finset.univ.image Q).card=12 := by
      change (Finset.univ.image Q.toHom).card=12
      rw [Finset.card_image_of_injective _ Q.injective,Finset.card_univ,Fintype.card_fin]
    have hLe := Finset.card_le_card hSub
    have hUnion := Finset.card_union_le S T
    omega

  /- Existential opposite-corner selection at matching edges.  No quotient
  of cycle parametrizations or global cycle-count signature is needed. -/

  let TS_TripleAt {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
    ∃ A B C : (cycleGraph 12).Copy G,
      v∈Set.range A ∧ v∈Set.range B ∧ v∈Set.range C ∧
      Set.range A≠Set.range B ∧ Set.range A≠Set.range C ∧ Set.range B≠Set.range C

  have TS_support_ne_map {V : Type} {G : SimpleGraph V} (g : G ≃g G)
      (C D : (cycleGraph 12).Copy G) (hne : Set.range C≠Set.range D) :
      Set.range (g.toCopy.comp C)≠Set.range (g.toCopy.comp D) := by
    intro he
    apply hne
    ext v
    have hC := TM_range_comp_iso g C v
    have hD := TM_range_comp_iso g D v
    rw [he] at hC
    exact hC.symm.trans hD

  have TS_triple_everywhere {V : Type} {G : SimpleGraph V}
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) (htriple : ∃ v, TS_TripleAt G v) :
      ∀ v, TS_TripleAt G v := by
    obtain ⟨v,A,B,C,hA,hB,hC,hAB,hAC,hBC⟩ := htriple
    intro w
    obtain ⟨g,hg⟩ := hvt v w
    refine ⟨g.toCopy.comp A,g.toCopy.comp B,g.toCopy.comp C,?_,?_,?_,
      TS_support_ne_map g A B hAB,TS_support_ne_map g A C hAC,TS_support_ne_map g B C hBC⟩
    · rw [←hg]; exact (TM_range_comp_iso g A v).mpr hA
    · rw [←hg]; exact (TM_range_comp_iso g B v).mpr hB
    · rw [←hg]; exact (TM_range_comp_iso g C v).mpr hC

  have TS_two_distinct_other {V : Type} {G : SimpleGraph V} {v : V}
      (htriple : TS_TripleAt G v) (C : (cycleGraph 12).Copy G) :
      ∃ A B : (cycleGraph 12).Copy G, v∈Set.range A ∧ v∈Set.range B ∧
        Set.range A≠Set.range B ∧ Set.range A≠Set.range C ∧ Set.range B≠Set.range C := by
    obtain ⟨A,B,D,hA,hB,hD,hAB,hAD,hBD⟩ := htriple
    by_cases hAC : Set.range A=Set.range C
    · exact ⟨B,D,hB,hD,hBD,fun hBC => hAB (hAC.trans hBC.symm),
        fun hDC => hAD (hAC.trans hDC.symm)⟩
    · by_cases hBC : Set.range B=Set.range C
      · exact ⟨A,D,hA,hD,hAD,hAC,fun hDC => hBD (hBC.trans hDC.symm)⟩
      · exact ⟨A,B,hA,hB,hAB,hAC,hBC⟩

  have TS_align_edge {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
      (C : (cycleGraph 12).Copy G) {v w : V}
      (hv : v∈Set.range C) (hw : w∈Set.range C) (hadj : G.Adj v w) :
      ∃ D : (cycleGraph 12).Copy G, D 0=v ∧ D 1=w ∧ Set.range D=Set.range C := by
    obtain ⟨i,hi⟩ := hv
    obtain ⟨j,hj⟩ := hw
    have hij : (cycleGraph 12).Adj i j := (NF_copy_adj_iff hmin C i j).mp
      (by simpa only [hi,hj] using hadj)
    have hf : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → ∃ flip : Bool,
        DT_reindex i flip 0=i ∧ DT_reindex i flip 1=j := by decide
    obtain ⟨flip,h0,h1⟩ := hf i j hij
    refine ⟨DT_reparam C i flip,?_,?_,DT_range_reparam C i flip⟩
    · change C (DT_reindex i flip 0)=v
      rw [h0,hi]
    · change C (DT_reindex i flip 1)=w
      rw [h1,hj]

  have TS_neighbor_mem_iff {V : Type} {G : SimpleGraph V}
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
      (C : (cycleGraph 12).Copy G) (i : Fin 12) {x : V} (hx : G.Adj (C i) x) :
      x∈Set.range C ↔ x=C (i+1) ∨ x=C (i+11) := by
    constructor
    · rintro ⟨j,hj⟩
      have hij : (cycleGraph 12).Adj i j := (NF_copy_adj_iff hmin C i j).mp
        (by simpa only [hj] using hx)
      have hf : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → j=i+1 ∨ j=i+11 := by decide
      rcases hf i j hij with h | h
      · exact Or.inl (hj.symm.trans (congrArg C h))
      · exact Or.inr (hj.symm.trans (congrArg C h))
    · rintro (rfl | rfl)
      · exact ⟨i+1,rfl⟩
      · exact ⟨i+11,rfl⟩

  have TS_third_neighbor {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v=3) (v x y : V) (hxy : x≠y) :
      ∃ z, G.Adj v z ∧ z≠x ∧ z≠y := by
    classical
    by_contra hn
    have hsub : G.neighborFinset v ⊆ ({x,y} : Finset V) := by
      intro z hz
      have hz' : z=x ∨ z=y := by
        by_contra h
        exact hn ⟨z,(G.mem_neighborFinset _ _).mp hz,(not_or.mp h).1,(not_or.mp h).2⟩
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hz'
    have hle := Finset.card_le_card hsub
    have hc : (G.neighborFinset v).card=3 := hdeg v
    have hd : ({x,y} : Finset V).card=2 := by simp [hxy]
    omega

  have TS_cycle_one_of_two {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
      (hm : TM_HasMate G)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
      {v w x y : V} (hM : TM_mate hm v=w)
      (hN : G.neighborFinset v={w,x,y}) (hwx : w≠x) (hwy : w≠y) (hxy : x≠y)
      (C : (cycleGraph 12).Copy G) (hv : v∈Set.range C) :
      (x∈Set.range C ∧ y∉Set.range C) ∨ (y∈Set.range C ∧ x∉Set.range C) := by
    classical
    have hw : w∈Set.range C := by rw [←hM]; exact TM_mate_mem hm C hv
    obtain ⟨D,h0,h1,hR⟩ := TS_align_edge hmin C hv hw (by rw [←hM]; exact TM_mate_adj hm v)
    have hDx : G.Adj (D 0) x := by
      rw [h0]
      apply (G.mem_neighborFinset _ _).mp
      rw [hN]
      simp
    have hDy : G.Adj (D 0) y := by
      rw [h0]
      apply (G.mem_neighborFinset _ _).mp
      rw [hN]
      simp
    have hxiff : x∈Set.range D ↔ x=D 11 := by
      rw [TS_neighbor_mem_iff hmin D 0 hDx]
      change (x=D 1 ∨ x=D 11) ↔ x=D 11
      exact or_iff_right (by simpa only [h1] using hwx.symm)
    have hyiff : y∈Set.range D ↔ y=D 11 := by
      rw [TS_neighbor_mem_iff hmin D 0 hDy]
      change (y=D 1 ∨ y=D 11) ↔ y=D 11
      exact or_iff_right (by simpa only [h1] using hwy.symm)
    have h11 : D 11=x ∨ D 11=y := by
      have hh : D 11∈G.neighborFinset v := (G.mem_neighborFinset _ _).mpr
        (by rw [←h0]; exact D.toHom.map_rel' (by decide))
      rw [hN] at hh
      simp only [Finset.mem_insert,Finset.mem_singleton] at hh
      rcases hh with hh | hh | hh
      · exact False.elim ((by decide : (11 : Fin 12)≠1) (D.injective (hh.trans h1.symm)))
      · exact Or.inl hh
      · exact Or.inr hh
    rw [←hR]
    rcases h11 with h | h
    · exact Or.inl ⟨hxiff.mpr h.symm,fun hy => hxy (h.symm.trans (hyiff.mp hy).symm)⟩
    · exact Or.inr ⟨hyiff.mpr h.symm,fun hx => hxy ((hxiff.mp hx).trans h)⟩

  let TS_UniqueEdge {V : Type} (G : SimpleGraph V) (v x : V) : Prop :=
    ∀ C D : (cycleGraph 12).Copy G,
      v∈Set.range C → x∈Set.range C → v∈Set.range D → x∈Set.range D →
      Set.range C=Set.range D

  have TS_uniqueEdge_symm {V : Type} {G : SimpleGraph V} {v x : V}
      (h : TS_UniqueEdge G v x) : TS_UniqueEdge G x v := by
    intro C D hC1 hC0 hD1 hD0
    exact h C D hC0 hC1 hD0 hD1

  have TS_edge_covered {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      (hm : TM_HasMate G) (hdeg : ∀ v, G.degree v=3)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
      (htriple : ∀ v, TS_TripleAt G v) {v x : V}
      (hx : G.Adj v x) (hxM : x≠TM_mate hm v) :
      ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ x∈Set.range C := by
    classical
    by_contra hn
    have hnot : ∀ C : (cycleGraph 12).Copy G, v∈Set.range C → x∉Set.range C := by
      intro C hv hxC
      exact hn ⟨C,hv,hxC⟩
    obtain ⟨C,_,_,hv,_,_,_,_,_⟩ := htriple v
    have hw := TM_mate_mem hm C hv
    obtain ⟨D,h0,h1,hR⟩ := TS_align_edge hmin C hv hw (TM_mate_adj hm v)
    have hyx : D 11≠x := by
      intro h
      exact hnot C hv (hR ▸ (show x∈Set.range D from ⟨11,h⟩))
    have hwy : TM_mate hm v≠D 11 := by
      intro h
      exact (by decide : (1 : Fin 12)≠11) (D.injective (h1.trans h))
    have hN : G.neighborFinset v={TM_mate hm v,D 11,x} := by
      apply TC_neighborFinset_of_three hdeg
      · exact TM_mate_adj hm v
      · rw [←h0]; exact D.toHom.map_rel' (by decide)
      · exact hx
      · exact hwy
      · exact hxM.symm
      · exact hyx
    have hy : TM_Universal G v (D 11) := by
      refine ⟨by rw [←h0]; exact D.toHom.map_rel' (by decide),?_⟩
      intro E hvE
      rcases TS_cycle_one_of_two hm hmin rfl hN hwy hxM.symm hyx E hvE with h | h
      · exact h.1
      · exact False.elim (hnot E hvE h.1)
    exact hwy (TM_mate_eq_of_universal hm hy)

  have TS_cell_unique_general {V : Type} [Fintype V] {G : SimpleGraph V}
      [DecidableRel G.Adj] (hm : TM_HasMate G)
      (hdeg : ∀ v, G.degree v≤3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
      (hno5 : ¬DT_CleanTheta G 5)
      {v w x y : V} (hM : TM_mate hm v=w)
      (hx : G.Adj v x) (hy : G.Adj w y) (hxw : x≠w) (hyv : y≠v)
      (C D : (cycleGraph 12).Copy G)
      (hCv : v∈Set.range C) (hCx : x∈Set.range C) (hCy : y∈Set.range C)
      (hDv : v∈Set.range D) (hDx : x∈Set.range D) (hDy : y∈Set.range D) :
      Set.range C=Set.range D := by
    have hCw : w∈Set.range C := by rw [←hM]; exact TM_mate_mem hm C hCv
    have hDw : w∈Set.range D := by rw [←hM]; exact TM_mate_mem hm D hDv
    obtain ⟨E,h0,h1,hR⟩ := TS_align_edge hmin C hCv hCw (by rw [←hM]; exact TM_mate_adj hm v)
    have hxE : x∈Set.range E := hR.symm ▸ hCx
    have hyE : y∈Set.range E := hR.symm ▸ hCy
    have hx11 : x=E 11 := by
      have hh := (TS_neighbor_mem_iff hmin E 0 (by simpa only [h0] using hx)).mp hxE
      exact hh.resolve_left (by change x≠E 1; simpa only [h1] using hxw)
    have hy2 : y=E 2 := by
      have hh := (TS_neighbor_mem_iff hmin E 1 (by simpa only [h1] using hy)).mp hyE
      exact hh.resolve_right (by change y≠E 0; simpa only [h0] using hyv)
    apply hR.symm.trans
    apply TG_cell_unique hm hdeg hvt hmin hno5 E D
    · simpa only [h0,h1] using hM
    · simpa only [h0] using hDv
    · simpa only [h1] using hDw
    · simpa only [←hx11] using hDx
    · simpa only [←hy2] using hDy

  /- Either a unique-support connector or the global absence of such F edges
  supplies the opposite corner at this matching edge. -/
  have TS_opposite_aligned {V : Type} [Fintype V] {G : SimpleGraph V}
      [DecidableRel G.Adj] (hm : TM_HasMate G)
      (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
      (hno5 : ¬DT_CleanTheta G 5)
      (C : (cycleGraph 12).Copy G) (hM : TM_mate hm (C 0)=C 1)
      (htriple : TS_TripleAt G (C 0))
      (hselect : (TS_UniqueEdge G (C 0) (C 11) ∨ TS_UniqueEdge G (C 1) (C 2)) ∨
        (∀ v x, G.Adj v x → x≠TM_mate hm v → ¬TS_UniqueEdge G v x)) :
      ∃ E : (cycleGraph 12).Copy G,
        C 0∈Set.range E ∧ C 1∈Set.range E ∧ C 11∉Set.range E ∧ C 2∉Set.range E := by
    classical
    obtain ⟨p,hp,hp1,hp11⟩ := TS_third_neighbor hdeg (C 0) (C 1) (C 11)
      (fun h => (by decide : (1 : Fin 12)≠11) (C.injective h))
    obtain ⟨q,hq,hq0,hq2⟩ := TS_third_neighbor hdeg (C 1) (C 0) (C 2)
      (fun h => (by decide : (0 : Fin 12)≠2) (C.injective h))
    have hM1 : TM_mate hm (C 1)=C 0 := by rw [←hM,TM_mate_involution hm hvt]
    have hN0 : G.neighborFinset (C 0)={C 1,C 11,p} := by
      apply TC_neighborFinset_of_three hdeg
      · exact C.toHom.map_rel' (by decide)
      · exact C.toHom.map_rel' (by decide)
      · exact hp
      · exact fun h => (by decide : (1 : Fin 12)≠11) (C.injective h)
      · exact hp1.symm
      · exact hp11.symm
    have hN1 : G.neighborFinset (C 1)={C 0,C 2,q} := by
      apply TC_neighborFinset_of_three hdeg
      · exact C.toHom.map_rel' (by decide)
      · exact C.toHom.map_rel' (by decide)
      · exact hq
      · exact fun h => (by decide : (0 : Fin 12)≠2) (C.injective h)
      · exact hq0.symm
      · exact hq2.symm
    have choices0 (E : (cycleGraph 12).Copy G) (hv : C 0∈Set.range E) :=
      TS_cycle_one_of_two hm hmin hM hN0
        (fun h => (by decide : (1 : Fin 12)≠11) (C.injective h)) hp1.symm hp11.symm E hv
    have choices1 (E : (cycleGraph 12).Copy G) (hv : C 0∈Set.range E) :=
      TS_cycle_one_of_two hm hmin hM1 hN1
        (fun h => (by decide : (0 : Fin 12)≠2) (C.injective h)) hq0.symm hq2.symm E
        (by rw [←hM]; exact TM_mate_mem hm E hv)
    have finish (E : (cycleGraph 12).Copy G) (hv : C 0∈Set.range E)
        (hpE : p∈Set.range E) (hqE : q∈Set.range E) :
        ∃ E : (cycleGraph 12).Copy G,
          C 0∈Set.range E ∧ C 1∈Set.range E ∧ C 11∉Set.range E ∧ C 2∉Set.range E := by
      refine ⟨E,hv,by rw [←hM]; exact TM_mate_mem hm E hv,?_,?_⟩
      · rcases choices0 E hv with h | h
        · exact False.elim (h.2 hpE)
        · exact h.2
      · rcases choices1 E hv with h | h
        · exact False.elim (h.2 hqE)
        · exact h.2
    by_contra hn
    have hnotpq (E : (cycleGraph 12).Copy G) (hv : C 0∈Set.range E)
        (hpE : p∈Set.range E) : q∉Set.range E := by
      intro hqE
      exact hn (finish E hv hpE hqE)
    rcases hselect with huni | hnone
    · obtain ⟨A,B,hAv,hBv,hAB,hAC,hBC⟩ := TS_two_distinct_other htriple C
      have hAw : C 1∈Set.range A := by rw [←hM]; exact TM_mate_mem hm A hAv
      have hBw : C 1∈Set.range B := by rw [←hM]; exact TM_mate_mem hm B hBv
      rcases huni with huni | huni
      · have hA11 : C 11∉Set.range A := fun h => hAC (huni A C hAv h ⟨0,rfl⟩ ⟨11,rfl⟩)
        have hB11 : C 11∉Set.range B := fun h => hBC (huni B C hBv h ⟨0,rfl⟩ ⟨11,rfl⟩)
        have hAp : p∈Set.range A := by
          rcases choices0 A hAv with h | h
          · exact False.elim (hA11 h.1)
          · exact h.1
        have hBp : p∈Set.range B := by
          rcases choices0 B hBv with h | h
          · exact False.elim (hB11 h.1)
          · exact h.1
        have hA2 : C 2∈Set.range A := by
          rcases choices1 A hAv with h | h
          · exact h.1
          · exact False.elim (hnotpq A hAv hAp h.1)
        have hB2 : C 2∈Set.range B := by
          rcases choices1 B hBv with h | h
          · exact h.1
          · exact False.elim (hnotpq B hBv hBp h.1)
        exact hAB (TS_cell_unique_general hm (fun v => (hdeg v).le) hvt hmin hno5 hM hp
          (C.toHom.map_rel' (by decide)) hp1
          (fun h => (by decide : (2 : Fin 12)≠0) (C.injective h)) A B hAv hAp hA2 hBv hBp hB2)
      · have hA2 : C 2∉Set.range A := fun h => hAC (huni A C hAw h ⟨1,rfl⟩ ⟨2,rfl⟩)
        have hB2 : C 2∉Set.range B := fun h => hBC (huni B C hBw h ⟨1,rfl⟩ ⟨2,rfl⟩)
        have hAq : q∈Set.range A := by
          rcases choices1 A hAv with h | h
          · exact False.elim (hA2 h.1)
          · exact h.1
        have hBq : q∈Set.range B := by
          rcases choices1 B hBv with h | h
          · exact False.elim (hB2 h.1)
          · exact h.1
        have hA11 : C 11∈Set.range A := by
          rcases choices0 A hAv with h | h
          · exact h.1
          · exact False.elim (hnotpq A hAv h.1 hAq)
        have hB11 : C 11∈Set.range B := by
          rcases choices0 B hBv with h | h
          · exact h.1
          · exact False.elim (hnotpq B hBv h.1 hBq)
        exact hAB (TS_cell_unique_general hm (fun v => (hdeg v).le) hvt hmin hno5 hM
          (C.toHom.map_rel' (by decide)) hq
          (fun h => (by decide : (11 : Fin 12)≠1) (C.injective h)) hq0
          A B hAv hA11 hAq hBv hB11 hBq)
    · have hnp : ¬TS_UniqueEdge G (C 0) p := hnone _ _ hp (by simpa only [hM] using hp1)
      simp only [TS_UniqueEdge,not_forall] at hnp
      obtain ⟨A,B,hAv,hAp,hBv,hBp,hAB⟩ := hnp
      have hA2 : C 2∈Set.range A := by
        rcases choices1 A hAv with h | h
        · exact h.1
        · exact False.elim (hnotpq A hAv hAp h.1)
      have hB2 : C 2∈Set.range B := by
        rcases choices1 B hBv with h | h
        · exact h.1
        · exact False.elim (hnotpq B hBv hBp h.1)
      exact hAB (TS_cell_unique_general hm (fun v => (hdeg v).le) hvt hmin hno5 hM hp
        (C.toHom.map_rel' (by decide)) hp1
        (fun h => (by decide : (2 : Fin 12)≠0) (C.injective h)) A B hAv hAp hA2 hBv hBp hB2)

  have TS_align_side {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v≤3)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
      (C E : (cycleGraph 12).Copy G)
      (h0 : C 0∈Set.range E) (h1 : C 1∈Set.range E)
      (hn11 : C 11∉Set.range E) (hn2 : C 2∉Set.range E) :
      ∃ a : (cycleGraph 12).Copy G, a 0=C 0 ∧ a 1=C 1 ∧ Set.range a=Set.range E ∧
        (∀ i : Fin 12, a i∈Set.range C → i=0 ∨ i=1) := by
    obtain ⟨a,ha0,ha1,haR⟩ := TS_align_edge hmin E h0 h1 (C.toHom.map_rel' (by decide))
    have hpat := TG_edge_intersection_of_divergence hdeg hmin C E h0 h1 hn11 hn2
    refine ⟨a,ha0,ha1,haR,?_⟩
    intro i hi
    obtain ⟨j,hj⟩ := hi
    have hjE : C j∈Set.range E := by rw [hj,←haR]; exact ⟨i,rfl⟩
    rcases (hpat j).mp hjE with hj0 | hj1
    · exact Or.inl (a.injective (hj.symm.trans (by subst j; exact ha0.symm)))
    · exact Or.inr (a.injective (hj.symm.trans (by subst j; exact ha1.symm)))

  /- A clean theta3 with an uncovered turn gives theta5 or C32.  The theorem
  does not close the fully covered-turn theta3 case. -/

  have TU_cycle32_of_opposite_sides {V : Type} [Fintype V] {G : SimpleGraph V}
      [DecidableRel G.Adj] (hm : TM_HasMate G) (hdeg : ∀ v, G.degree v≤3)
      (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
      (hbip : G.IsBipartite) (hno5 : ¬DT_CleanTheta G 5)
      (C A B : (cycleGraph 12).Copy G)
      (hA0 : C 0∈Set.range A) (hA1 : C 1∈Set.range A)
      (hnA11 : C 11∉Set.range A) (hnA2 : C 2∉Set.range A)
      (hB2 : C 2∈Set.range B) (hB3 : C 3∈Set.range B)
      (hnB1 : C 1∉Set.range B) (hnB4 : C 4∉Set.range B) : cycleGraph 32 ⊑ G := by
    obtain ⟨a,ha0,ha1,haR,haOnly⟩ := TS_align_side hdeg hmin C A hA0 hA1 hnA11 hnA2
    let r := DT_reparam C 2 false
    have hrR : Set.range r=Set.range C := DT_range_reparam C 2 false
    obtain ⟨b,hb0,hb1,hbR,hbOnly⟩ := TS_align_side hdeg hmin r B hB2 hB3 hnB1 hnB4
    have hb0' : b 0=C 2 := hb0
    have hb1' : b 1=C 3 := hb1
    have hd : Disjoint (Set.range a) (Set.range b) := by
      apply TG_outer_disjoint hm hdeg hvt hmin hbip hno5 a b
        (show C 1∈Set.range a from ⟨1,ha1⟩) (show C 2∈Set.range b from ⟨0,hb0'⟩)
        (C.toHom.map_rel' (by decide))
      · simpa only [haR] using hnA2
      · simpa only [hbR] using hnB1
    apply CC_cycle32_of_clean_chain C a b ha0 ha1 hb0' hb1'
    · intro i j hij
      exact haOnly i ⟨j,hij.symm⟩
    · intro i j hij
      apply hbOnly i
      rw [hrR]
      exact ⟨j,hij.symm⟩
    · intro i j hij
      apply Set.disjoint_left.mp hd (show a i∈Set.range a from ⟨i,rfl⟩)
      exact ⟨j,hij.symm⟩

  have TU_matching_two_steps {V : Type} [Fintype V] {G : SimpleGraph V}
      (hm : TM_HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
      (C : (cycleGraph 12).Copy G) (hM : TM_mate hm (C 0)=C 1) :
      TM_mate hm (C 2)=C 3 := by
    have hn : ¬TM_mate hm (C 1)=C 2 := by
      intro h
      exact (TM_mate_forward_iff hm hvt hmin C 0).mp h hM
    exact (TM_mate_forward_iff hm hvt hmin C 1).mpr hn

  /- The C32 endgame needs only a canonical matching and a transported triple. -/
  have TU_cycle32_of_hasMate_triple_no_five {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (hm : TM_HasMate G)
      (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
      (hbip : G.IsBipartite) (htriple : ∃ v, TS_TripleAt G v)
      (hno5 : ¬DT_CleanTheta G 5) : cycleGraph 32 ⊑ G := by
    classical
    have hEvery := TS_triple_everywhere hvt htriple
    by_cases huni : ∃ v x, G.Adj v x ∧ x≠TM_mate hm v ∧ TS_UniqueEdge G v x
    · obtain ⟨v,x,hvx,hxM,huni⟩ := huni
      obtain ⟨D,hDv,hDx⟩ := TS_edge_covered hm hdeg hmin hEvery hvx hxM
      obtain ⟨C,h0,h1,h2,hR⟩ := TC_align_two_path hmin D
        (TM_mate_adj hm v).symm hvx hxM.symm (TM_mate_mem hm D hDv) hDv hDx
      have hM0 : TM_mate hm (C 0)=C 1 := by rw [h0,h1,TM_mate_involution hm hvt]
      have hM2 := TU_matching_two_steps hm hvt hmin C hM0
      have huniC : TS_UniqueEdge G (C 1) (C 2) := by simpa only [h1,h2] using huni
      obtain ⟨A,hA0,hA1,hnA11,hnA2⟩ := TS_opposite_aligned hm hdeg hvt hmin hno5 C hM0
        (hEvery (C 0)) (Or.inl (Or.inr huniC))
      let r := DT_reparam C 2 false
      have hMr : TM_mate hm (r 0)=r 1 := hM2
      have huniR : TS_UniqueEdge G (r 0) (r 11) := TS_uniqueEdge_symm huniC
      obtain ⟨B,hB2,hB3,hnB1,hnB4⟩ := TS_opposite_aligned hm hdeg hvt hmin hno5 r hMr
        (hEvery (r 0)) (Or.inl (Or.inl huniR))
      exact TU_cycle32_of_opposite_sides hm (fun v => (hdeg v).le) hvt hmin hbip hno5
        C A B hA0 hA1 hnA11 hnA2 hB2 hB3 hnB1 hnB4
    · have hnone : ∀ v x, G.Adj v x → x≠TM_mate hm v → ¬TS_UniqueEdge G v x := by
        intro v x hx hxM hU
        exact huni ⟨v,x,hx,hxM,hU⟩
      obtain ⟨v,D,_,_,_,_,_,_,_,_⟩ := htriple
      obtain ⟨C,hM0⟩ : ∃ C : (cycleGraph 12).Copy G, TM_mate hm (C 0)=C 1 := by
        rcases TM_mate_on_cycle hm hmin D 0 with h | h
        · exact ⟨D,h⟩
        · refine ⟨DT_reparam D 11 false,?_⟩
          change TM_mate hm (D 11)=D 0
          change TM_mate hm (D 0)=D 11 at h
          rw [←h,TM_mate_involution hm hvt]
      have hM2 := TU_matching_two_steps hm hvt hmin C hM0
      obtain ⟨A,hA0,hA1,hnA11,hnA2⟩ := TS_opposite_aligned hm hdeg hvt hmin hno5 C hM0
        (hEvery (C 0)) (Or.inr hnone)
      let r := DT_reparam C 2 false
      have hMr : TM_mate hm (r 0)=r 1 := hM2
      obtain ⟨B,hB2,hB3,hnB1,hnB4⟩ := TS_opposite_aligned hm hdeg hvt hmin hno5 r hMr
        (hEvery (r 0)) (Or.inr hnone)
      exact TU_cycle32_of_opposite_sides hm (fun v => (hdeg v).le) hvt hmin hbip hno5
        C A B hA0 hA1 hnA11 hnA2 hB2 hB3 hnB1 hnB4

  /- The uncovered-turn part of the clean theta3 case reduces to theta5 or C32. -/
  have TU_theta_three_missing_forces_five_or_cycle32 {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
      (hbip : G.IsBipartite) (htriple : ∃ v, TS_TripleAt G v)
      (htheta : DT_CleanTheta G 3)
      (hbad : ∃ v, ¬TC_TurnSupport G v) :
      DT_CleanTheta G 5 ∨ cycleGraph 32 ⊑ G := by
    classical
    by_cases h5 : DT_CleanTheta G 5
    · exact Or.inl h5
    · exact Or.inr (TU_cycle32_of_hasMate_triple_no_five G
        (TM_hasMate_of_clean_theta_three_missing G hdeg hvt htheta hbad)
        hdeg hvt hmin hbip htriple h5)

  have TU_cycle_length_ge_twelve {V : Type} {G : SimpleGraph V}
      (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
      (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G) :
      ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length := by
    intro v q hq
    have h3 := hq.three_le_length
    obtain ⟨n,hn⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
    by_contra hlt
    have hcases : q.length=4 ∨ q.length=6 ∨ q.length=8 ∨ q.length=10 := by omega
    rcases hcases with hL | hL | hL | hL
    · exact h4 ((cycleGraph_isContained_iff (by decide : 2<4)).mpr ⟨v,q,hq,hL⟩)
    · exact h6 ((cycleGraph_isContained_iff (by decide : 2<6)).mpr ⟨v,q,hq,hL⟩)
    · exact h8 ((cycleGraph_isContained_iff (by decide : 2<8)).mpr ⟨v,q,hq,hL⟩)
    · exact h10 ((cycleGraph_isContained_iff (by decide : 2<10)).mpr ⟨v,q,hq,hL⟩)

  have TU_theta_three_missing_forces_five_or_cycle32_forbidden {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
      (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
      (htriple : ∃ v, TS_TripleAt G v) (htheta : DT_CleanTheta G 3)
      (hbad : ∃ v, ¬TC_TurnSupport G v) :
      DT_CleanTheta G 5 ∨ cycleGraph 32 ⊑ G :=
    TU_theta_three_missing_forces_five_or_cycle32 G hdeg hvt
      (TU_cycle_length_ge_twelve hbip h4 h6 h8 h10) hbip htriple htheta hbad

  /- A natural covering reduction for theta3: only full turn coverage and the
  theta5 alternative remain when no C32 is available. -/
  have TU_theta_three_triple_forces_full_turns_or_five_or_cycle32 {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
      (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
      (htriple : ∃ v, TS_TripleAt G v) (htheta : DT_CleanTheta G 3) :
      (∀ v, TC_TurnSupport G v) ∨
        DT_CleanTheta G 5 ∨ cycleGraph 32 ⊑ G := by
    classical
    by_cases hfull : ∀ v, TC_TurnSupport G v
    · exact Or.inl hfull
    · exact Or.inr (TU_theta_three_missing_forces_five_or_cycle32_forbidden G hdeg hvt
        hbip h4 h6 h8 h10 htriple htheta (not_forall.mp hfull))

  /- A triple of shortest-cycle supports supplies the branch needed by the
  canonical-matching proof; no specified clean theta length is required. -/

  have TP_hasMate_of_branch_missing {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (A B : (cycleGraph 12).Copy G) (h0 : A 0=B 0) (h1 : A 1=B 1)
      (hA11B : A 11∉Set.range B) (hB11A : B 11∉Set.range A)
      (hbad : ∃ v, ¬TC_TurnSupport G v) : TM_HasMate G := by
    classical
    obtain ⟨z,hz⟩ := hbad
    have hbad0 : ¬TC_TurnSupport G (A 0) := by
      intro h
      obtain ⟨g,hg⟩ := hvt (A 0) z
      exact hz (by simpa only [hg] using TC_turnSupport_map g h)
    have hN : G.neighborFinset (A 0)={A 1,A 11,B 11} := by
      apply TC_neighborFinset_of_three hdeg
      · exact A.toHom.map_rel' (by decide)
      · exact A.toHom.map_rel' (by decide)
      · rw [h0]; exact B.toHom.map_rel' (by decide)
      · exact fun h => (by decide : (1 : Fin 12)≠11) (A.injective h)
      · rw [h1]
        exact fun h => (by decide : (1 : Fin 12)≠11) (B.injective h)
      · exact fun h => hA11B ⟨11,h.symm⟩
    have hp : TM_Universal G (A 0) (A 1) := by
      refine ⟨A.toHom.map_rel' (by decide),?_⟩
      exact TC_common_neighbor_of_missing_turn hN
        ⟨A,⟨0,rfl⟩,⟨1,rfl⟩,⟨11,rfl⟩⟩
        ⟨B,⟨0,h0.symm⟩,⟨1,h1.symm⟩,⟨11,rfl⟩⟩ hbad0
    have huniq : ∀ w, TM_Universal G (A 0) w → w=A 1 := by
      intro w hw
      have hwA := hw.2 A ⟨0,rfl⟩
      have hwB := hw.2 B ⟨0,h0.symm⟩
      have hwN := (G.mem_neighborFinset _ _).mpr hw.1
      rw [hN] at hwN
      simp only [Finset.mem_insert,Finset.mem_singleton] at hwN
      rcases hwN with h | h | h
      · exact h
      · exact False.elim (hA11B (h ▸ hwB))
      · exact False.elim (hB11A (h ▸ hwA))
    intro v
    obtain ⟨g,hg⟩ := hvt (A 0) v
    refine ⟨g (A 1),by simpa only [hg] using TM_universal_map g hp,?_⟩
    intro w hw
    have hw' : TM_Universal G (A 0) (g.symm w) := by
      have hh := TM_universal_map g.symm hw
      simpa only [←hg,g.symm_apply_apply] using hh
    have he := congrArg g (huniq _ hw')
    simpa using he

  have TP_hasMate_of_triple_missing {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
      (htriple : ∃ v, TS_TripleAt G v)
      (hbad : ∃ v, ¬TC_TurnSupport G v) : TM_HasMate G := by
    obtain ⟨v,C,D,_,hCv,hDv,_,hCD,_,_⟩ := htriple
    have hmeet : ∃ i, C i∈Set.range D := by
      obtain ⟨i,hi⟩ := hCv
      exact ⟨i,by rw [hi]; exact hDv⟩
    obtain ⟨s,l,hl,hpat⟩ := CI_intersection_interval
      (fun v => (hdeg v).le) hmin C D hCD hmeet
    obtain ⟨A,B,_,_,hmem,heq⟩ := DT_align_interval hmin C D s l hl hpat
    have hA11B : A 11∉Set.range B := by
      intro h
      have := (hmem 11).mp h
      have := l.isLt
      omega
    have hB11A : B 11∉Set.range A := by
      rintro ⟨i,hi⟩
      have hil := (hmem i).mp ⟨11,hi.symm⟩
      have hi11 : i=11 := B.injective ((heq i hil).symm.trans hi)
      subst i
      have := l.isLt
      omega
    exact TP_hasMate_of_branch_missing G hdeg hvt A B
      (heq 0 (by omega)) (heq 1 (by simpa using hl)) hA11B hB11A hbad

  have TP_triple_missing_turn_forces_five_or_cycle32 {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
      (hbip : G.IsBipartite) (htriple : ∃ v, TS_TripleAt G v)
      (hbad : ∃ v, ¬TC_TurnSupport G v) :
      DT_CleanTheta G 5 ∨ cycleGraph 32 ⊑ G := by
    classical
    by_cases h5 : DT_CleanTheta G 5
    · exact Or.inl h5
    · exact Or.inr (TU_cycle32_of_hasMate_triple_no_five G
        (TP_hasMate_of_triple_missing G hdeg hvt hmin htriple hbad)
        hdeg hvt hmin hbip htriple h5)

  have TP_cycle_length_ge_twelve {V : Type} {G : SimpleGraph V}
      (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
      (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G) :
      ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length := by
    intro v q hq
    have h3 := hq.three_le_length
    obtain ⟨n,hn⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
    by_contra hlt
    have hcases : q.length=4 ∨ q.length=6 ∨ q.length=8 ∨ q.length=10 := by omega
    rcases hcases with hL | hL | hL | hL
    · exact h4 ((cycleGraph_isContained_iff (by decide : 2<4)).mpr ⟨v,q,hq,hL⟩)
    · exact h6 ((cycleGraph_isContained_iff (by decide : 2<6)).mpr ⟨v,q,hq,hL⟩)
    · exact h8 ((cycleGraph_isContained_iff (by decide : 2<8)).mpr ⟨v,q,hq,hL⟩)
    · exact h10 ((cycleGraph_isContained_iff (by decide : 2<10)).mpr ⟨v,q,hq,hL⟩)

  /- Missing ordered C12 two-path coverage forces theta5 or C32 in the triple
  case, with no clean-theta premise. -/
  have TP_triple_missing_data {V : Type} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
      (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
      (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
      (htriple : ∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
        v∈Set.range c ∧ v∈Set.range d ∧ v∈Set.range e ∧
        Set.range c≠Set.range d ∧ Set.range c≠Set.range e ∧ Set.range d≠Set.range e)
      (hmissing : ¬∀ u v w, G.Adj u v → G.Adj v w → u≠w →
        ∃ c : (cycleGraph 12).Copy G, c 0=u ∧ c 1=v ∧ c 2=w) :
      (∃ a b : (cycleGraph 12).Copy G,
        (∀ i : Fin 12, a i∈Set.range b ↔ i.val≤5) ∧
        (∀ i : Fin 12, i.val≤5 → a i=b i)) ∨ cycleGraph 32 ⊑ G := by
    classical
    have girth := TP_cycle_length_ge_twelve hbip h4 h6 h8 h10
    have bad : ∃ v, ¬TC_TurnSupport G v := by
      by_contra hn
      have full : ∀ v, TC_TurnSupport G v := by
        intro v
        by_contra hv
        exact hn ⟨v,hv⟩
      apply hmissing
      intro u v w huv hvw huw
      obtain ⟨C,hv,hu,hw⟩ := full v u w huv.symm hvw huw
      obtain ⟨D,h0,h1,h2,_⟩ := TC_align_two_path girth C huv hvw huw hu hv hw
      exact ⟨D,h0,h1,h2⟩
    exact TP_triple_missing_turn_forces_five_or_cycle32 G hdeg hvt girth hbip htriple bad
  exact TP_triple_missing_data G hdeg hvt hbip h4 h6 h8 h10 htriple hmissing

end ThetaTripleMissingInline

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2

open SimpleGraph Finset Function

/-- The unique-support theorem with only its actual graph hypotheses. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x : V),
    (∀ v : V, ∃ c : (cycleGraph 12).Copy G, v ∈ Set.range c) →
    (∀ (c d : (cycleGraph 12).Copy G) (v : V),
      v ∈ Set.range c → v ∈ Set.range d → Set.range c = Set.range d) →
    (∀ v, G.degree v = 3) →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- The direct C32 theorem for exactly two dodecagon supports through every vertex. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V),
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    (∀ x : V, ∃ c d : (cycleGraph 12).Copy G,
      x ∈ Set.range c ∧ x ∈ Set.range d ∧ Set.range c ≠ Set.range d ∧
      ∀ e : (cycleGraph 12).Copy G, x ∈ Set.range e →
        Set.range e = Set.range c ∨ Set.range e = Set.range d) →
    cycleGraph 32 ⊑ G


/-- All original open-case premises, with the proved coverage-or-theta5 normal form. -/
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
    (¬ ∀ c d : (cycleGraph 12).Copy G,
      c 0 = d 0 → c 1 = d 1 → c 2 = d 2 → Set.range c = Set.range d) →
    ((∀ u v w, G.Adj u v → G.Adj v w → u≠w →
        ∃ C : (cycleGraph 12).Copy G, C 0=u ∧ C 1=v ∧ C 2=w) ∨
      ∃ A B : (cycleGraph 12).Copy G,
        (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val≤5) ∧
        (∀ i : Fin 12, i.val≤5 → A i=B i)) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- Three supports force C32 when every two-edge path determines its support. -/
def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) →
    G.IsBipartite →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    (∀ c d : (cycleGraph 12).Copy G,
      c 0 = d 0 → c 1 = d 1 → c 2 = d 2 → Set.range c = Set.range d) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    (∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e) →
    cycleGraph 32 ⊑ G

/-- Automorphism transport preserves membership in a displayed cycle support. -/
lemma mem_transport_iff {V : Type*} {G : SimpleGraph V} (g : G ≃g G)
    (c : (cycleGraph 12).Copy G) (v : V) :
    g v ∈ Set.range (g.toCopy.comp c) ↔ v ∈ Set.range c := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, g.injective hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩

/-- Two distinct supports at one vertex transport to two distinct supports everywhere. -/
lemma two_supports_everywhere {V : Type*} {G : SimpleGraph V}
    (transitive : ∀ x y, ∃ g : G ≃g G, g x = y)
    (v : V) (c d : (cycleGraph 12).Copy G)
    (hc : v ∈ Set.range c) (hd : v ∈ Set.range d) (hne : Set.range c ≠ Set.range d) :
    ∀ x : V, ∃ a b : (cycleGraph 12).Copy G,
      x ∈ Set.range a ∧ x ∈ Set.range b ∧ Set.range a ≠ Set.range b := by
  intro x
  obtain ⟨g, hg⟩ := transitive v x
  refine ⟨g.toCopy.comp c, g.toCopy.comp d, ?_, ?_, ?_⟩
  · rw [← hg]
    exact (mem_transport_iff g c v).mpr hc
  · rw [← hg]
    exact (mem_transport_iff g d v).mpr hd
  · intro he
    apply hne
    ext z
    rw [← mem_transport_iff g c z, ← mem_transport_iff g d z, he]

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1.H2 := by
  intro hq1 hq2 hthree hq4 V G _ _ hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h12 h16
    hcover hcollar hoverlap heven hsize hpow hprime hinvol
  classical
  obtain ⟨x⟩ := hconn.nonempty
  have hcover' : ∀ v : V, ∃ c : (cycleGraph 12).Copy G, v ∈ Set.range c := by
    intro v
    obtain ⟨c, hc⟩ := hcover v
    exact ⟨c, 0, hc⟩
  by_cases hunique : ∀ (c d : (cycleGraph 12).Copy G) (v : V),
      v ∈ Set.range c → v ∈ Set.range d → Set.range c = Set.range d
  · exact hq1 V G x hcover' hunique hdeg hodd h4 h6 h8 h10
  · push_neg at hunique
    obtain ⟨c, d, v, hc, hd, hne⟩ := hunique
    have hpairs := two_supports_everywhere htrans v c d hc hd hne
    by_cases htriple : ∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
        v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
        Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e
    · by_cases hpath : ∀ c d : (cycleGraph 12).Copy G,
          c 0 = d 0 → c 1 = d 1 → c 2 = d 2 → Set.range c = Set.range d
      · have hc32 := hq4 V G hdeg hbip h4 h6 h8 h10 hpath htrans htriple
        exact ⟨5, by decide, by simpa using hc32⟩
      · have hfinish := hthree V G hconn hbridge hdeg htrans hbip hodd h4 h6 h8 h10 h12 h16 hcover
          hcollar hoverlap heven hsize hpow hprime hinvol htriple hpath
        by_cases hall : ∀ u v w, G.Adj u v → G.Adj v w → u≠w →
            ∃ C : (cycleGraph 12).Copy G, C 0=u ∧ C 1=v ∧ C 2=w
        · exact hfinish (Or.inl hall)
        · rcases ThetaTripleMissingInline.triple_missing_data G hdeg htrans hbip h4 h6 h8 h10
              htriple hall with hfive | hc32
          · exact hfinish (Or.inr hfive)
          · exact ⟨5,by decide,by simpa using hc32⟩
    · have htwo : ∀ y : V, ∃ a b : (cycleGraph 12).Copy G,
          y ∈ Set.range a ∧ y ∈ Set.range b ∧ Set.range a ≠ Set.range b ∧
          ∀ e : (cycleGraph 12).Copy G, y ∈ Set.range e →
            Set.range e = Set.range a ∨ Set.range e = Set.range b := by
        intro y
        obtain ⟨a, b, ha, hb, hab⟩ := hpairs y
        refine ⟨a, b, ha, hb, hab, ?_⟩
        intro e he
        by_cases hea : Set.range e = Set.range a
        · exact Or.inl hea
        · right
          by_contra heb
          exact htriple ⟨y, a, b, e, ha, hb, he, hab,
            (fun h => hea h.symm), (fun h => heb h.symm)⟩
      have hc32 := hq2 V G x hdeg htrans hbip h4 h6 h8 h10 htwo
      exact ⟨5, by decide, by simpa using hc32⟩

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2
