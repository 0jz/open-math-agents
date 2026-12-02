import OMAStatements.S_mo_136648

namespace OMA.S_mo_136648
open SimpleGraph
open scoped BigOperators

lemma layerCard {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p] :
    Nat.card {v // p v} = (Finset.univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma layers_iff_profile {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    (G : SimpleGraph (Vertices d)) (r : Vertices d) :
    HasLayers d G r ↔ G.Connected ∧ HasProfile d G r := by
  classical
  constructor
  · rintro ⟨l, hzero, hcard, hadj, hparent⟩
    have hex : ∀ v, ∃ p : G.Walk v r, p.length = (l v).val := by
      intro v
      induction hn : (l v).val using Nat.strong_induction_on generalizing v with
      | h n ih =>
        by_cases hv : v = r
        · subst v
          exact ⟨.nil, by simpa [(hzero r).2 rfl] using hn⟩
        · obtain ⟨u, huv, hu⟩ := hparent v hv
          obtain ⟨p, hp⟩ := ih (l u).val (by omega) u rfl
          exact ⟨.cons huv.symm p, by simp only [Walk.length_cons]; omega⟩
    have hc : G.Connected := ⟨fun u v => by
      obtain ⟨p, _⟩ := hex u
      obtain ⟨q, _⟩ := hex v
      exact ⟨p.append q.reverse⟩⟩
    have lower {u v} (p : G.Walk u v) : (l u).val ≤ (l v).val + p.length := by
      induction p with
      | nil => simp
      | cons h p ih =>
        have hh := (hadj _ _ h).1
        simp only [Walk.length_cons]
        omega
    have heq (v) : G.dist r v = (l v).val := by
      rw [SimpleGraph.dist_comm]
      obtain ⟨p, hp⟩ := hex v
      obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist v r
      have h₁ := G.dist_le p
      have h₂ := lower q
      have h₃ : (l r).val = 0 := by simp [(hzero r).2 rfl]
      omega
    have hed (v) : G.edist r v = ((l v).val : ℕ∞) := by
      rw [← (hc r v).coe_dist_eq_edist, heq]
    refine ⟨hc, ?_, ?_⟩
    · have hle : G.eccent r ≤ (k : ℕ∞) := by
        rw [eccent_def]
        exact iSup_le fun v => by rw [hed]; exact_mod_cast (Nat.le_of_lt_succ (l v).isLt)
      refine le_antisymm hle ?_
      cases k with
      | zero => simp
      | succ n =>
        let i : Fin (n + 1) := ⟨n, by omega⟩
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hcard i]; exact hd i)
        have hh := edist_le_eccent (G := G) (u := r) (v := v)
        rw [hed, (Finset.mem_filter.mp hv).2] at hh
        exact hh
    · intro i
      rw [layerCard, ← hcard i]
      congr 1
      ext v
      simp [heq, Fin.ext_iff]
  · rintro ⟨hc, he, hcard⟩
    have hb (v) : G.dist r v < k + 1 := by
      have hh := edist_le_eccent (G := G) (u := r) (v := v)
      rw [← (hc r v).coe_dist_eq_edist, he] at hh
      have hh' : G.dist r v ≤ k := by exact_mod_cast hh
      omega
    refine ⟨fun v => ⟨G.dist r v, hb v⟩, ?_, ?_, ?_, ?_⟩
    · intro v
      simpa [Fin.ext_iff, SimpleGraph.dist_comm (u := r) (v := v)] using (hc.dist_eq_zero_iff (u := v) (v := r))
    · intro i
      rw [← hcard i, layerCard]
      congr 1
      ext v
      simp [Fin.ext_iff]
    · intro u v h
      change G.dist r u ≤ G.dist r v + 1 ∧ G.dist r v ≤ G.dist r u + 1
      rcases h.diff_dist_adj (u := r) with hh | hh | hh <;> omega
    · intro v hv
      obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v r
      cases p with
      | nil => exact (hv rfl).elim
      | @cons _ u _ h p =>
        refine ⟨u, h.symm, ?_⟩
        change G.dist r u + 1 = G.dist r v
        have hu := G.dist_le p
        rw [SimpleGraph.dist_comm (u := u)] at hu
        rw [Walk.length_cons, SimpleGraph.dist_comm (u := v)] at hp
        have ht := hc.dist_triangle (u := r) (v := u) (w := v)
        rw [dist_eq_one_iff_adj.mpr h.symm] at ht
        omega

lemma layers_iso {k : ℕ} {d : Fin k → ℕ} {G H : SimpleGraph (Vertices d)}
    (e : G ≃g H) {r : Vertices d} (h : HasLayers d G r) : HasLayers d H (e r) := by
  classical
  obtain ⟨l, hz, hc, ha, hp⟩ := h
  refine ⟨fun v => l (e.symm v), ?_, ?_, ?_, ?_⟩
  · intro v
    rw [hz]
    exact ⟨fun h => by rw [← h, e.apply_symm_apply], fun h => by rw [h, e.symm_apply_apply]⟩
  · intro i
    rw [← hc i, ← layerCard, ← layerCard]
    exact Nat.card_congr (e.symm.toEquiv.subtypeEquiv (fun _ => Iff.rfl))
  · intro u v huv
    exact ha _ _ (e.symm.map_rel_iff.mpr huv)
  · intro v hv
    have hv' : e.symm v ≠ r := fun h => hv (by rw [← h, e.apply_symm_apply])
    obtain ⟨u, hu, hlu⟩ := hp _ hv'
    refine ⟨e u, ?_, ?_⟩
    · simpa using e.map_rel_iff.mpr hu
    · simpa using hlu

lemma degree_iso {V : Type} [Fintype V] {G H : SimpleGraph V}
    (e : G ≃g H) {c : ℕ} (h : DegreeBound G c) : DegreeBound H c := by
  classical
  unfold DegreeBound at *
  intro v
  rw [← e.symm.degree_eq v]
  exact h (e.symm v)

lemma edge_iso {V : Type} [Fintype V] {G H : SimpleGraph V} (e : G ≃g H) :
    Nat.card ↑G.edgeSet = Nat.card ↑H.edgeSet := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, ← edgeFinset_card]
  exact e.card_edgeFinset_eq

abbrev GoodIso {V : Type} (root : Option V) (P : SimpleGraph V → Prop) :=
  ∀ ⦃G H⦄ (e : G ≃g H), FixesRoot root ⇑e → P G → P H

def rootPerm {V : Type} (root : Option V) : Subgroup (Equiv.Perm V) where
  carrier := {f | FixesRoot root ⇑f}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b ha hb r hr
    change a (b r) = r
    rw [hb r hr, ha r hr]
  inv_mem' := by
    intro a ha r hr
    change a.symm r = r
    apply a.injective
    rw [Equiv.apply_symm_apply, ha r hr]

abbrev GoodGraphs {V : Type} (P : SimpleGraph V → Prop) := {G // P G}

abbrev graphAction {V : Type} (root : Option V) (P : SimpleGraph V → Prop)
    (stable : GoodIso root P) : MulAction (rootPerm root) (GoodGraphs P) where
  smul a G := ⟨G.val.comap a.val.symm,
    stable (SimpleGraph.Iso.comap a.val.symm G.val).symm a.property G.property⟩
  one_smul G := by
    apply Subtype.ext
    ext u v
    rfl
  mul_smul a b G := by
    apply Subtype.ext
    ext u v
    rfl

lemma graphOrbit {V : Type} (root : Option V) (P : SimpleGraph V → Prop)
    (stable : GoodIso root P) :
    letI := graphAction root P stable
    Nonempty (IsoClasses root P ≃ Quotient (MulAction.orbitRel (rootPerm root) (GoodGraphs P))) := by
  letI := graphAction root P stable
  refine ⟨Quot.congrRight (fun G H => ?_)⟩
  change (∃ e : G.val ≃g H.val, FixesRoot root ⇑e) ↔ ∃ a : rootPerm root, a • H = G
  constructor
  · rintro ⟨e, he⟩
    have he' : FixesRoot root ⇑e.symm := by
      intro r hr
      apply e.injective
      rw [e.apply_symm_apply, he r hr]
    refine ⟨⟨e.symm.toEquiv, he'⟩, Subtype.ext ?_⟩
    ext u v
    change H.val.Adj (e u) (e v) ↔ G.val.Adj u v
    exact e.map_rel_iff
  · rintro ⟨a, ha⟩
    subst G
    exact ⟨SimpleGraph.Iso.comap a.val.symm H.val, (a⁻¹).property⟩

lemma graphFixed {V : Type} (root : Option V) (P : SimpleGraph V → Prop)
    (stable : GoodIso root P) (a : rootPerm root) (G : GoodGraphs P) :
    letI := graphAction root P stable
    G ∈ MulAction.fixedBy (GoodGraphs P) a ↔
      ∀ u v, G.val.Adj (a.val u) (a.val v) ↔ G.val.Adj u v := by
  letI := graphAction root P stable
  change a • G = G ↔ _
  constructor
  · intro h u v
    have hh := congrArg Subtype.val h
    have ha : (G.val.comap a.val.symm).Adj (a.val u) (a.val v) ↔
        G.val.Adj (a.val u) (a.val v) := by rw [show G.val.comap a.val.symm = G.val from hh]
    simpa [SimpleGraph.comap] using ha.symm
  · intro h
    apply Subtype.ext
    ext u v
    change G.val.Adj (a.val.symm u) (a.val.symm v) ↔ G.val.Adj u v
    simpa using (h (a.val.symm u) (a.val.symm v)).symm

noncomputable def allowedPerms {V : Type} [Fintype V] (root : Option V) : Finset (Equiv.Perm V) := by
  classical
  exact Finset.univ.filter (fun (σ : Equiv.Perm V) => FixesRoot root σ.toFun)

lemma mem_allowedPerms {V : Type} [Fintype V] (root : Option V) (a : Equiv.Perm V) :
    a ∈ allowedPerms root ↔ FixesRoot root a.toFun := by
  classical
  simp [allowedPerms]

lemma generalBurnside {V : Type} [Fintype V] [Finite (SimpleGraph V)] (root : Option V)
    (P : SimpleGraph V → Prop) (stable : GoodIso root P) (F : Equiv.Perm V → ℕ)
    (hF : ∀ a : rootPerm root, letI := graphAction root P stable
      F a.val = Nat.card (MulAction.fixedBy (GoodGraphs P) a)) :
    Nat.card (IsoClasses root P) =
      (∑ a ∈ allowedPerms root, F a) / (allowedPerms root).card := by
  classical
  letI := graphAction root P stable
  letI : Fintype (rootPerm root) := Fintype.subtype (allowedPerms root) (mem_allowedPerms root)
  letI (a : rootPerm root) : Fintype (MulAction.fixedBy (GoodGraphs P) a) := Fintype.ofFinite _
  letI : Fintype (Quotient (MulAction.orbitRel (rootPerm root) (GoodGraphs P))) := Fintype.ofFinite _
  obtain ⟨e⟩ := graphOrbit root P stable
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  have hcard : Fintype.card (rootPerm root) = (allowedPerms root).card :=
    Fintype.subtype_card _ (mem_allowedPerms root)
  have hsum : (∑ a ∈ allowedPerms root, F a) = ∑ a : rootPerm root, F a.val :=
    Finset.sum_subtype _ (mem_allowedPerms root) F
  rw [← hcard, hsum]
  simp_rw [hF, Nat.card_eq_fintype_card]
  rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group,
    Nat.mul_div_cancel _ Fintype.card_pos]

noncomputable def allEdges (V : Type) [Fintype V] : Finset (Sym2 V) := by
  classical
  exact (Finset.univ : Finset V).sym2.filter (fun e => ¬ e.IsDiag)

lemma mem_allEdges {V : Type} [Fintype V] (e : Sym2 V) : e ∈ allEdges V ↔ ¬e.IsDiag := by
  classical
  simp [allEdges]

lemma edgeSet_from_finset {V : Type} [Fintype V] {E : Finset (Sym2 V)}
    (hE : E ⊆ allEdges V) : (fromEdgeSet (E : Set (Sym2 V))).edgeSet = E := by
  rw [edgeSet_fromEdgeSet]
  ext e
  exact ⟨fun h => h.1, fun h => ⟨h, (mem_allEdges e).1 (hE h)⟩⟩

noncomputable def edgeEquiv (V : Type) [Fintype V] :
    {E // E ∈ (allEdges V).powerset} ≃ SimpleGraph V := by
  classical
  refine { toFun := fun E => fromEdgeSet (E.val : Set (Sym2 V))
           invFun := fun G => ⟨G.edgeFinset, Finset.mem_powerset.mpr ?_⟩
           left_inv := ?_
           right_inv := ?_ }
  · intro e he
    exact (mem_allEdges e).2 (not_isDiag_of_mem_edgeFinset he)
  · intro E
    apply Subtype.ext
    apply Finset.coe_injective
    rw [coe_edgeFinset, edgeSet_from_finset (Finset.mem_powerset.mp E.property)]
  · intro G
    simp

lemma finsetNatCard {V : Type} (s : Finset V) : Nat.card ↥s = s.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

lemma edge_card {V : Type} [Fintype V] {E : Finset (Sym2 V)}
    (hE : E ⊆ allEdges V) : Nat.card ↑(fromEdgeSet (E : Set (Sym2 V))).edgeSet = E.card := by
  rw [edgeSet_from_finset hE]
  exact finsetNatCard E

noncomputable def countedEdges {V : Type} [Fintype V] (ok : SimpleGraph V → ℕ → Prop)
    (a : Equiv.Perm V) : Finset (Finset (Sym2 V)) := by
  classical
  exact (allEdges V).powerset.filter fun E =>
    let G := fromEdgeSet (E : Set (Sym2 V))
    ok G E.card ∧ (∀ u v, G.Adj (a u) (a v) ↔ G.Adj u v)

lemma count_eq {V : Type} [Fintype V] (ok : SimpleGraph V → ℕ → Prop)
    (a : Equiv.Perm V) (P Q : SimpleGraph V → Prop)
    (hq : ∀ G, Q G ↔ ∀ u v, G.Adj (a u) (a v) ↔ G.Adj u v)
    (hp : ∀ G, P G ↔ ok G (Nat.card ↑G.edgeSet)) :
    (countedEdges ok a).card = Nat.card {G : {G // P G} // Q G.val} := by
  classical
  rw [← finsetNatCard]
  let e := edgeEquiv V
  have pred (E : {E // E ∈ (allEdges V).powerset}) :
      E.val ∈ countedEdges ok a ↔ P (e E) ∧ Q (e E) := by
    rw [hp, hq, show Nat.card ↑(e E).edgeSet = E.val.card from
      edge_card (Finset.mem_powerset.mp E.property)]
    unfold countedEdges
    rw [Finset.mem_filter, and_iff_right E.property]
    rfl
  let f : ↥(countedEdges ok a) → {G : {G // P G} // Q G.val} := fun E =>
    let E' : {E // E ∈ (allEdges V).powerset} := ⟨E.val, (Finset.mem_filter.mp E.property).1⟩
    ⟨⟨e E', ((pred E').1 E.property).1⟩, ((pred E').1 E.property).2⟩
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro E F h
    apply Subtype.ext
    exact congrArg (fun X : {E // E ∈ (allEdges V).powerset} => X.val)
      (e.injective (congrArg (fun x => x.val.val) h))
  · intro G
    let E := e.symm G.val.val
    have h : e E = G.val.val := e.apply_symm_apply _
    have hE : E.val ∈ countedEdges ok a := (pred E).2 (by rw [h]; exact ⟨G.val.property, G.property⟩)
    exact ⟨⟨E.val, hE⟩, Subtype.ext (Subtype.ext h)⟩

lemma countByEdges_correct {V : Type} [Fintype V] (root : Option V)
    (P : SimpleGraph V → Prop) (ok : SimpleGraph V → ℕ → Prop)
    (stable : GoodIso root P) (hp : ∀ G, P G ↔ ok G (Nat.card ↑G.edgeSet)) :
    Nat.card (IsoClasses root P) = CountByEdges root ok := by
  classical
  letI : Finite (SimpleGraph V) := Finite.of_equiv _ (edgeEquiv V)
  change Nat.card (IsoClasses root P) =
    (∑ a ∈ allowedPerms root, (countedEdges ok a).card) / (allowedPerms root).card
  apply generalBurnside root P stable
  intro a
  letI := graphAction root P stable
  let Q : SimpleGraph V → Prop := fun G => ∀ u v, G.Adj (a.val u) (a.val v) ↔ G.Adj u v
  rw [count_eq ok a.val P Q (fun _ => Iff.rfl) hp]
  exact Nat.card_congr ((Equiv.refl (GoodGraphs P)).subtypeEquiv
    (fun G => (graphFixed root P stable a G).symm))

lemma tree_layers {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    (G : SimpleGraph (Vertices d)) (r : Vertices d) :
    (G.IsTree ∧ HasProfile d G r) ↔ Nat.card ↑G.edgeSet = (∑ i, d i) ∧ HasLayers d G r := by
  have hv : Nat.card (Vertices d) = (∑ i, d i) + 1 := by simp
  rw [isTree_iff_connected_and_card, hv, Nat.add_right_cancel_iff, layers_iff_profile hd]
  tauto

end OMA.S_mo_136648

open OMA.S_mo_136648

theorem OMA.solution : type_of% @OMA.S_mo_136648.main := by
  intro k d hd
  dsimp only
  have stable : GoodIso (some (0 : Vertices d))
      (fun G => G.IsTree ∧ HasProfile d G 0) := by
    intro G H e hr h
    apply (tree_layers hd H 0).2
    obtain ⟨hn, hl⟩ := (tree_layers hd G 0).1 h
    have he := hr 0 rfl
    exact ⟨(edge_iso e).symm.trans hn, he ▸ layers_iso e hl⟩
  refine ⟨countByEdges_correct _ _ _ stable (fun G => tree_layers hd G 0), ?_, ?_⟩
  · intro c
    apply countByEdges_correct
    · intro G H e hroot h
      exact ⟨stable e hroot h.1, degree_iso e h.2⟩
    · intro G
      exact and_congr_left' (tree_layers hd G 0)
  · have hiff (G : SimpleGraph (Vertices d)) :
        (G.Connected ∧ ∃ r, HasProfile d G r) ↔ ∃ r, HasLayers d G r := by
      constructor
      · rintro ⟨hc, r, hr⟩
        exact ⟨r, (layers_iff_profile hd G r).2 ⟨hc, hr⟩⟩
      · rintro ⟨r, hr⟩
        obtain ⟨hc, hp⟩ := (layers_iff_profile hd G r).1 hr
        exact ⟨hc, r, hp⟩
    apply countByEdges_correct
    · intro G H e _ h
      obtain ⟨r, hr⟩ := (hiff G).1 h
      exact (hiff H).2 ⟨e r, layers_iso e hr⟩
    · exact hiff
