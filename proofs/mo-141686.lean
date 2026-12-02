import OMAStatements.S_mo_141686
open SimpleGraph OMA.S_mo_141686
open scoped BigOperators

namespace OMA

lemma omaBound {A : Type*} [Fintype A] (G : SimpleGraph A) (U V : Set A)
    (h : G.IsBipartiteWith U V) (hc : U ∪ V = Set.univ) (he : U.ncard = V.ncard) : S_mo_141686.upperBounds G U V := by
  classical
  unfold S_mo_141686.upperBounds bipartiteIndependenceNumber
  dsimp only
  let cand := (Finset.univ : Finset A).powerset.filter (fun (I : Finset A) =>
    G.IsIndepSet (↑I : Set A) ∧ (I.filter fun x => x ∈ U).card = (I.filter fun x => x ∈ V).card)
  have parts (I : Finset A) (hi : I ∈ cand) : G.IsIndepSet (↑I : Set A) ∧
      (I.filter fun x => x ∈ U).card = (I.filter fun x => x ∈ V).card := (Finset.mem_filter.mp hi).2
  change cand.sup Finset.card ≤ _ ∧ _
  have cardV : V.toFinset.card = U.ncard := (Set.ncard_eq_toFinset_card' V).symm.trans he.symm
  have rest (I : Finset A) (hi : I ∈ cand) :
      I.card = 2 * (I.filter fun x => x ∈ U).card ∧
      (V.toFinset \ I).card + (I.filter fun x => x ∈ U).card = U.ncard := by
    have dis : Disjoint (I.filter fun x => x ∈ U) (I.filter fun x => x ∈ V) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact Set.disjoint_left.mp h.disjoint (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have hu : (I.filter fun x => x ∈ U) ∪ (I.filter fun x => x ∈ V) = I := by
      ext x
      have hu' : x ∈ U ∨ x ∈ V := by
        change x ∈ U ∪ V
        rw [hc]
        trivial
      simp only [Finset.mem_union, Finset.mem_filter]
      aesop
    have hv : V.toFinset ∩ I = I.filter fun x => x ∈ V := by
      ext x
      simp [and_comm]
    have hv' := Finset.card_sdiff_add_card_eq_card (s := V.toFinset ∩ I) (t := V.toFinset) Finset.inter_subset_left
    have hh : V.toFinset \ (V.toFinset ∩ I) = V.toFinset \ I := by
      ext x
      simp
    rw [hh, hv, cardV, ← (parts I hi).2] at hv'
    have hcard := Finset.card_union_of_disjoint dis
    rw [hu, ← (parts I hi).2] at hcard
    exact ⟨by omega, hv'⟩
  have nei (I : Finset A) (hi : I ∈ cand) {x : A} (hx : x ∈ I) (hxu : x ∈ U) :
      G.neighborFinset x ⊆ V.toFinset \ I := by
    intro y hy
    have ha : G.Adj x y := by simpa using hy
    apply Finset.mem_sdiff.mpr
    constructor
    · rw [Set.mem_toFinset]
      rcases h.mem_of_adj ha with h' | h'
      · exact h'.2
      · exact (Set.disjoint_left.mp h.disjoint hxu h'.1).elim
    · intro hyi
      exact (parts I hi).1 hx hyi ha.ne ha
  constructor
  · apply Finset.sup_le
    intro I hi
    obtain ⟨hcI, hcV⟩ := rest I hi
    by_cases hp : 0 < (I.filter fun x => x ∈ U).card
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp hp
      obtain ⟨hxI, hxU⟩ := Finset.mem_filter.mp hx
      have hh := Finset.card_le_card (nei I hi hxI hxU)
      rw [G.card_neighborFinset_eq_degree] at hh
      have := G.minDegree_le_degree x
      omega
    · omega
  · intro k hk hr
    change cand.sup Finset.card ≤ _
    apply Finset.sup_le
    intro I hi
    obtain ⟨hcI, hcV⟩ := rest I hi
    let L := I.filter fun x => x ∈ U
    let R := V.toFinset \ I
    have eqn (x : A) (hx : x ∈ L) : R.filter (G.Adj x) = G.neighborFinset x := by
      have hs := nei I hi (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
      ext y
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨And.right, fun hy => ⟨hs (by simpa using hy), hy⟩⟩
    have one (T : Finset A) : T.card = ∑ _ ∈ T, (1 : ℕ) := by simp
    have hs : (∑ x ∈ L, (R.filter (G.Adj x)).card) = (∑ y ∈ R, (L.filter (G.Adj y)).card) := by
      simp only [one, Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [adj_comm]
    have constant (T : Finset A) : (∑ _ ∈ T, k) = T.card * k := by simp
    have hl : (∑ x ∈ L, (R.filter (G.Adj x)).card) = L.card * k := by
      rw [← constant L]
      apply Finset.sum_congr rfl
      intro x hx
      rw [eqn x hx, G.card_neighborFinset_eq_degree, hr x]
    have hh : (∑ y ∈ R, (L.filter (G.Adj y)).card) ≤ R.card * k := by
      rw [← constant R]
      apply Finset.sum_le_sum
      intro y _
      rw [← hr y, ← G.card_neighborFinset_eq_degree]
      apply Finset.card_le_card
      intro x hx
      simpa using (Finset.mem_filter.mp hx).2
    have hle : L.card ≤ R.card := Nat.le_of_mul_le_mul_right (hl ▸ hs.symm ▸ hh) hk
    change (I.filter fun x => x ∈ U).card ≤ (V.toFinset \ I).card at hle
    omega

lemma omaExample : completeBipartiteExample := by
  classical
  unfold completeBipartiteExample
  dsimp only
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  let U : Set (Fin 3 ⊕ Fin 3) := Set.range Sum.inl
  let V : Set (Fin 3 ⊕ Fin 3) := Set.range Sum.inr
  have h : G.IsBipartiteWith U V := by
    constructor
    · rw [Set.disjoint_left]
      rintro _ ⟨l, rfl⟩ ⟨r, hr⟩
      cases hr
    · intro x y hxy
      cases x <;> cases y <;> simp_all [G, U, V]
  have hc : U ∪ V = Set.univ := by
    ext x
    cases x <;> simp [U, V]
  have hu : U.ncard = 3 := by
    simpa [U, Nat.card_eq_fintype_card] using Set.ncard_range_of_injective (f := (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)) Sum.inl_injective
  have hv : V.ncard = 3 := by
    simpa [V, Nat.card_eq_fintype_card] using Set.ncard_range_of_injective (f := (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)) Sum.inr_injective
  have hr : G.IsRegularOfDegree 3 := by
    intro x
    rw [← G.card_neighborFinset_eq_degree]
    cases x with
    | inl l =>
      have hN : G.neighborFinset (Sum.inl l) = V.toFinset := by
        ext x
        cases x <;> simp [G, V]
      rw [hN, ← Set.ncard_eq_toFinset_card', hv]
    | inr r =>
      have hN : G.neighborFinset (Sum.inr r) = U.toFinset := by
        ext x
        cases x <;> simp [G, U]
      rw [hN, ← Set.ncard_eq_toFinset_card', hu]
  refine ⟨h, hc, hu.trans hv.symm, hr, ?_, ?_⟩
  · intro d hd
    simp at hd
    rcases d with _ | d
    · norm_num at hd
    rcases d with _ | d
    · norm_num at hd
    rcases d with _ | d
    · norm_num at hd
    · rw [show d + 1 + 1 + 1 = d + 3 by omega, pow_add] at hd
      omega
  · have hb := omaBound G U V h hc (hu.trans hv.symm)
    unfold S_mo_141686.upperBounds at hb
    have hh := hb.1
    rw [hu, hr.minDegree_eq] at hh
    exact Nat.eq_zero_of_le_zero hh

def routeWeight {w : ℕ} (f : ℕ → Finset (Fin w)) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (r + 1), (f i).card

def routeDelta {w : ℕ} (f : ℕ → Finset (Fin w)) (r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (r + 1), rowImbalance i (f i)

structure Route {w : ℕ} (M : Finset (Finset (Fin w))) (first : Finset (Fin w))
    (r : ℕ) (last : Finset (Fin w)) (d : ℤ) (f : ℕ → Finset (Fin w)) : Prop where
  start : f 0 = first
  finish : f r = last
  legal : ∀ i ≤ r, f i ∈ M
  step : ∀ i < r, Disjoint (f i) (f (i+1))
  delta : routeDelta f r = d

lemma optLower {w : ℕ} {M : Finset (Finset (Fin w))} {first last : Finset (Fin w)}
    {r : ℕ} {d : ℤ} {f : ℕ → Finset (Fin w)} (hf : Route M first r last d f) :
    (routeWeight f r : WithBot ℕ) ≤ rowOpt M first r last d := by
  classical
  induction r generalizing last d with
  | zero =>
    have he : last = first := hf.finish.symm.trans hf.start
    have hd : d = rowImbalance 0 last := by
      simpa [routeDelta, hf.finish] using hf.delta.symm
    simp [rowOpt, he, hd, routeWeight, hf.finish]
  | succ r ih =>
    have hd : routeDelta f r = d - rowImbalance (r+1) last := by
      have ht := hf.delta
      unfold routeDelta at ht ⊢
      rw [Finset.sum_range_succ, hf.finish] at ht
      omega
    have hl := ih (last := f r) (d := d - rowImbalance (r+1) last)
      ⟨hf.start, rfl, fun i hi => hf.legal i (by omega), fun i hi => hf.step i (by omega), hd⟩
    have hmem : f r ∈ M.filter (fun prev => Disjoint prev last) :=
      Finset.mem_filter.mpr ⟨hf.legal r (by omega), hf.finish ▸ hf.step r (by omega)⟩
    have hsup := Finset.le_sup (f := fun prev => rowOpt M first r prev (d - rowImbalance (r+1) last)) hmem
    rw [rowOpt, routeWeight, Finset.sum_range_succ, hf.finish]
    exact (WithBot.coe_add (routeWeight f r) last.card).le.trans (add_le_add_left (hl.trans hsup) _)

lemma optWitness {w : ℕ} {M : Finset (Finset (Fin w))} {first last : Finset (Fin w)}
    {r : ℕ} {d : ℤ} (hm : last ∈ M) (hn : rowOpt M first r last d ≠ ⊥) :
    ∃ f, Route M first r last d f ∧ rowOpt M first r last d = (routeWeight f r : WithBot ℕ) := by
  classical
  induction r generalizing last d with
  | zero =>
    by_cases hh : last = first ∧ d = rowImbalance 0 last
    · rw [rowOpt, if_pos hh]
      obtain ⟨he, hd⟩ := hh
      refine ⟨fun _ => last, ⟨he, rfl, fun _ _ => hm, fun i hi => (Nat.not_lt_zero i hi).elim, ?_⟩, ?_⟩
      · simpa [routeDelta] using hd.symm
      · simp [routeWeight]
    · simp [rowOpt, hh] at hn
  | succ r ih =>
    let S := M.filter (fun prev => Disjoint prev last)
    let g := fun prev => rowOpt M first r prev (d - rowImbalance (r+1) last)
    have he : rowOpt M first (r+1) last d = S.sup g + (last.card : WithBot ℕ) := by rw [rowOpt]
    have hb : S.sup g ≠ ⊥ := by
      intro h
      simp [he, h] at hn
    have hs : S.Nonempty := by
      by_contra! h
      exact hb (by rw [h, Finset.sup_empty])
    obtain ⟨p, hp, hpg⟩ := Finset.exists_mem_eq_sup S hs g
    obtain ⟨hpm, hpl⟩ := Finset.mem_filter.mp hp
    obtain ⟨f, hf, hfg⟩ := ih hpm (show g p ≠ ⊥ by rwa [← hpg])
    let F := fun i => if i = r + 1 then last else f i
    have hF (i : ℕ) (hi : i ≤ r) : F i = f i := if_neg (by omega)
    have hlast : F (r+1) = last := if_pos rfl
    have hd : routeDelta F r = routeDelta f r := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hF i (by have := Finset.mem_range.mp hi; omega)]
    have hw : routeWeight F r = routeWeight f r := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hF i (by have := Finset.mem_range.mp hi; omega)]
    refine ⟨F, ⟨(hF 0 (by omega)).trans hf.start, hlast, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      by_cases h : i = r+1
      · simpa [h, hlast] using hm
      · rw [hF i (by omega)]
        exact hf.legal i (by omega)
    · intro i hi
      rw [hF i (by omega)]
      by_cases h : i = r
      · rw [h, hlast, hf.finish]
        exact hpl
      · rw [hF (i+1) (by omega)]
        exact hf.step i (by omega)
    · unfold routeDelta at ⊢
      rw [Finset.sum_range_succ, hlast]
      change routeDelta F r + _ = _
      rw [hd, hf.delta]
      omega
    · have he' : routeWeight F (r+1) = routeWeight f r + last.card := by
        unfold routeWeight
        rw [Finset.sum_range_succ, hlast]
        exact congrArg (fun n : ℕ => n + last.card) hw
      rw [he, hpg, show g p = _ from hfg, he']
      exact (WithBot.coe_add (routeWeight f r) last.card).symm

def cells {w : ℕ} (f : ℕ → Finset (Fin w)) (h : ℕ) : Finset (Fin h × Fin w) :=
  Finset.univ.filter fun p => p.2 ∈ f p.1.val

@[simp] lemma memCells {h w : ℕ} {f : ℕ → Finset (Fin w)} {p : Fin h × Fin w} :
    p ∈ cells f h ↔ p.2 ∈ f p.1.val := by simp [cells]

lemma cardFromRows {h w : ℕ} (J : Finset (Fin h × Fin w)) (f : ℕ → Finset (Fin w))
    (hf : ∀ (i : Fin h) (j : Fin w), (i,j) ∈ J ↔ j ∈ f i.val) :
    J.card = ∑ i ∈ Finset.range h, (f i).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (f i).card) h]
  apply Finset.sum_congr rfl
  intro i _
  have he : J.filter (fun p => p.1 = i) = (f i.val).map ⟨Prod.mk i, fun _ _ h => congrArg Prod.snd h⟩ := by
    ext p
    rcases p with ⟨a,b⟩
    simp only [Finset.mem_filter, Finset.mem_map, hf]
    constructor
    · rintro ⟨hb, rfl⟩
      exact ⟨b, hb, rfl⟩
    · rintro ⟨j, hj, he⟩
      change (i,j) = (a,b) at he
      cases he
      exact ⟨hj,rfl⟩
  rw [he, Finset.card_map]

lemma balanceCells {w : ℕ} (f : ℕ → Finset (Fin w)) (r : ℕ) :
    let U : Set (Fin (r+1) × Fin w) := {p | (p.1.val + p.2.val) % 2 = 0}
    ((cells f (r+1)).filter fun p => p ∈ U).card = ((cells f (r+1)).filter fun p => p ∈ Uᶜ).card ↔
      routeDelta f r = 0 := by
  classical
  intro U
  have he := cardFromRows ((cells f (r+1)).filter fun p => p ∈ U)
    (fun i => (f i).filter fun j => (i+j.val)%2 = 0) (by intro i j; simp [U])
  have ho := cardFromRows ((cells f (r+1)).filter fun p => p ∈ Uᶜ)
    (fun i => (f i).filter fun j => (i+j.val)%2 = 1) (by
      intro i j
      simp only [Finset.mem_filter, memCells, Set.mem_compl_iff, U, Set.mem_ofPred_eq]
      exact and_congr_right (fun _ => by omega))
  rw [he, ho]
  simp only [routeDelta, rowImbalance, Finset.sum_sub_distrib, ← Nat.cast_sum]
  omega

lemma pathIndep {h w : ℕ} (f : ℕ → Finset (Fin w)) :
    (grid false h w).IsIndepSet (↑(cells f h) : Set (Fin h × Fin w)) ↔
      (∀ i < h, f i ∈ rowMasks false w) ∧ (∀ i, i+1 < h → Disjoint (f i) (f (i+1))) := by
  have hr (S : Finset (Fin w)) : S ∈ rowMasks false w ↔
      ∀ i ∈ S, ∀ j ∈ S, i.val + 1 ≠ j.val := by
    simp only [rowMasks, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Bool.false_eq_true, if_false]
    constructor
    · intro hh i hi j hj he
      exact hh i hi j hj (by rintro rfl; omega) he
    · exact fun hh i hi j hj _ => hh i hi j hj
  have adj (p q : Fin h × Fin w) : (grid false h w).Adj p q ↔
      ((p.1.val+1 = q.1.val ∨ q.1.val+1 = p.1.val) ∧ p.2 = q.2) ∨
      ((p.2.val+1 = q.2.val ∨ q.2.val+1 = p.2.val) ∧ p.1 = q.1) := by
    simp [grid, gridAxis, boxProd_adj, pathGraph_adj]
  constructor
  · intro hf
    constructor
    · intro i hi
      rw [hr]
      intro j hj k hk hEq
      let a : Fin h := ⟨i, hi⟩
      have ha := (adj (a,j) (a,k)).mpr (Or.inr ⟨Or.inl hEq, rfl⟩)
      exact hf (Finset.mem_coe.mpr (memCells.mpr hj)) (Finset.mem_coe.mpr (memCells.mpr hk)) ha.ne ha
    · intro i hi
      rw [Finset.disjoint_left]
      intro j hj hk
      let a : Fin h := ⟨i, by omega⟩
      let b : Fin h := ⟨i+1, hi⟩
      have ha := (adj (a,j) (b,j)).mpr (Or.inl ⟨Or.inl rfl, rfl⟩)
      exact hf (Finset.mem_coe.mpr (memCells.mpr hj)) (Finset.mem_coe.mpr (memCells.mpr hk)) ha.ne ha
  · rintro ⟨hf, hs⟩ p hp q hq _ ha
    have hp' := memCells.mp (Finset.mem_coe.mp hp)
    have hq' := memCells.mp (Finset.mem_coe.mp hq)
    rcases (adj p q).mp ha with ⟨hv, he⟩ | ⟨hh, he⟩
    · rcases hv with hv | hv
      · rw [← hv, ← he] at hq'
        exact Finset.disjoint_left.mp (hs _ (hv.symm ▸ q.1.isLt)) hp' hq'
      · rw [← hv, he] at hp'
        exact Finset.disjoint_left.mp (hs _ (hv.symm ▸ p.1.isLt)) hq' hp'
    · rw [← he] at hq'
      have ht := (hr _).mp (hf _ p.1.isLt)
      rcases hh with hh | hh
      · exact ht _ hp' _ hq' hh
      · exact ht _ hq' _ hp' hh

lemma gridPath (r w : ℕ) :
    let U : Set (Fin (r+1) × Fin w) := {p | (p.1.val + p.2.val) % 2 = 0}
    (bipartiteIndependenceNumber (grid false (r+1) w) U Uᶜ : WithBot ℕ) =
      transferValue false (r+1) w := by
  classical
  intro U
  let M := rowMasks false w
  let C := (Finset.univ : Finset (Fin (r+1) × Fin w)).powerset.filter
    (fun (I : Finset (Fin (r+1) × Fin w)) => (grid false (r+1) w).IsIndepSet (↑I : Set _) ∧
      (I.filter fun p => p ∈ U).card = (I.filter fun p => p ∈ Uᶜ).card)
  have hC (I : Finset (Fin (r+1) × Fin w)) : I ∈ C ↔ (grid false (r+1) w).IsIndepSet (↑I : Set _) ∧
      (I.filter fun p => p ∈ U).card = (I.filter fun p => p ∈ Uᶜ).card := by simp [C]
  have characterize (f : ℕ → Finset (Fin w)) : cells f (r+1) ∈ C ↔ Route M (f 0) r (f r) 0 f := by
    have hbc := balanceCells f r
    dsimp only at hbc
    rw [hC, pathIndep, hbc]
    constructor
    · rintro ⟨⟨hm, hs⟩, hd⟩
      exact ⟨rfl, rfl, fun i hi => hm i (by omega), fun i hi => hs i (by omega), hd⟩
    · intro hf
      exact ⟨⟨fun i hi => hf.legal i (by omega), fun i hi => hf.step i (by omega)⟩, hf.delta⟩
  have count (f : ℕ → Finset (Fin w)) : (cells f (r+1)).card = routeWeight f r :=
    cardFromRows _ _ (fun _ _ => memCells)
  have hv : transferValue false (r+1) w = M.sup (fun first => M.sup (fun last => rowOpt M first r last 0)) := by
    simp [transferValue, M]
  have hnum : bipartiteIndependenceNumber (grid false (r+1) w) U Uᶜ = C.sup Finset.card := by
    unfold bipartiteIndependenceNumber
    dsimp only
    congr 1
    ext I
    rw [hC]
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    apply and_congr_right
    intro _
    have fEq (P : Fin (r+1) × Fin w → Prop) (d₁ d₂ : DecidablePred P) :
        (@Finset.filter _ P d₁ I).card = (@Finset.filter _ P d₂ I).card := by
      apply congrArg Finset.card
      ext x
      simp only [Finset.mem_filter]
    exact Iff.of_eq (congrArg₂ Eq (fEq _ _ _) (fEq _ _ _))
  rw [hnum, hv]
  apply le_antisymm
  · have hc : C.Nonempty := ⟨∅, (hC _).mpr (by simp)⟩
    obtain ⟨I, hI, hIopt⟩ := Finset.exists_mem_eq_sup C hc Finset.card
    let f := fun i => if hi : i < r+1 then (Finset.univ : Finset (Fin w)).filter (fun j => (⟨i, hi⟩,j) ∈ I) else ∅
    have hEq : cells f (r+1) = I := by
      ext p
      rcases p with ⟨i,j⟩
      have hi : i.val ≤ r := Nat.lt_succ_iff.mp i.isLt
      simp [f, hi]
    have hf : Route M (f 0) r (f r) 0 f := (characterize f).mp (hEq.symm ▸ hI)
    rw [hIopt, ← hEq, count]
    have hl := Finset.le_sup (f := fun last => rowOpt M (f 0) r last 0) (hf.legal r le_rfl)
    have hh := Finset.le_sup (f := fun first => M.sup (fun last => rowOpt M first r last 0)) (hf.legal 0 (Nat.zero_le _))
    exact (optLower hf).trans (hl.trans hh)
  · apply Finset.sup_le
    intro first _
    apply Finset.sup_le
    intro last hlast
    by_cases hb : rowOpt M first r last 0 = ⊥
    · simp [hb]
    · obtain ⟨f,hf,he⟩ := optWitness hlast hb
      have hm : cells f (r+1) ∈ C := (characterize f).mpr ⟨rfl, rfl, hf.legal, hf.step, hf.delta⟩
      rw [he, ← count]
      exact WithBot.coe_le_coe.mpr (Finset.le_sup (f := Finset.card) hm)

lemma gridAnswer : gridEvaluation false := by
  intro m n hm _
  generalize hh : 2 * m = h
  cases h with
  | zero => omega
  | succ r => exact gridPath r (2*n)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_141686.main := by
  exact ⟨OMA.omaExample, fun _ _ G U V h hc he => OMA.omaBound G U V h hc he, Or.inl OMA.gridAnswer⟩
