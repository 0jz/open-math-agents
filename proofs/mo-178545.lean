import OMAStatements.S_mo_178545
import Mathlib

open Finset SimpleGraph OMA.S_mo_178545
open scoped Classical

private lemma fin_sum_eq_range {N : ℕ} (f : Fin N → ℤ) :
    (∑ i : Fin N, f i) = ∑ j ∈ Finset.range N, if h : j < N then f ⟨j, h⟩ else 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos i.isLt]

private lemma criticalOrder_eq_one_of_isTree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) : criticalOrder G = 1 := by
  unfold criticalOrder
  have huniq : Unique {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := {
    default := ⟨G, le_rfl, hG⟩
    uniq := fun ⟨T, hTG, hT⟩ => by
      apply Subtype.ext
      have hsub : T.edgeFinset ⊆ G.edgeFinset := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        exact SimpleGraph.edgeSet_mono hTG he
      have hcard : G.edgeFinset.card ≤ T.edgeFinset.card := by
        have h1 := hT.card_edgeFinset
        have h2 := hG.card_edgeFinset
        omega
      have heq_fin : T.edgeFinset = G.edgeFinset := Finset.eq_of_subset_of_card_le hsub hcard
      ext u v
      have hmem : s(u, v) ∈ T.edgeFinset ↔ s(u, v) ∈ G.edgeFinset := by rw [heq_fin]
      simpa [SimpleGraph.mem_edgeFinset] using hmem
  }
  exact Nat.card_unique

private lemma isTree_pathGraph_succ (n : ℕ) : (SimpleGraph.pathGraph (n + 1)).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have hreach0 : ∀ i : Fin (n + 1), (SimpleGraph.pathGraph (n + 1)).Reachable 0 i := by
      rintro ⟨m, hm⟩
      induction m with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        have hprev := ih (by omega)
        have hadj : (SimpleGraph.pathGraph (n + 1)).Adj ⟨m, by omega⟩ ⟨m + 1, hm⟩ := by
          rw [SimpleGraph.pathGraph_adj]
          left
          rfl
        exact hprev.trans hadj.reachable
    refine ⟨fun u v => (hreach0 u).symm.trans (hreach0 v)⟩
  · have hedge : (SimpleGraph.pathGraph (n + 1)).edgeFinset =
        (Finset.range n).image (fun i =>
          if h : i + 1 < n + 1 then s((⟨i, by omega⟩ : Fin (n + 1)), ⟨i + 1, h⟩) else s(0, 0)) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.pathGraph_adj, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro (h | h)
          · refine ⟨u.val, by omega, ?_⟩
            rw [dif_pos (by omega : u.val + 1 < n + 1)]
            have hv : (⟨u.val + 1, by omega⟩ : Fin (n + 1)) = v := Fin.ext h
            rw [hv]
          · refine ⟨v.val, by omega, ?_⟩
            rw [dif_pos (by omega : v.val + 1 < n + 1)]
            have hu : (⟨v.val + 1, by omega⟩ : Fin (n + 1)) = u := Fin.ext h
            rw [hu, Sym2.eq_swap]
        · rintro ⟨i, hi, heq⟩
          rw [dif_pos (by omega : i + 1 < n + 1)] at heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; rw [← h1, ← h2]
          · right; rw [← h1, ← h2]
    have hcard_e : (SimpleGraph.pathGraph (n + 1)).edgeFinset.card = n := by
      rw [hedge, Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      dsimp only at hij
      rw [dif_pos (by omega), dif_pos (by omega)] at hij
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact congrArg Fin.val h1
      · have h1' := congrArg Fin.val h1
        have h2' := congrArg Fin.val h2
        dsimp only at h1' h2'
        omega
    have hnat_e : Nat.card ↑(SimpleGraph.pathGraph (n + 1)).edgeSet =
        (SimpleGraph.pathGraph (n + 1)).edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hnat_e, hcard_e, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma fire_sum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (x : V → ℤ) (v : V) : ∑ u : V, fire G x v u = ∑ u : V, x u := by
  unfold fire
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have hadj : (∑ u : V, if G.Adj v u then (1 : ℤ) else 0) = (G.degree v : ℤ) := by
    rw [Finset.sum_boole]
    congr 1
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  rw [hadj]
  ring

private lemma fire_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {x : V → ℤ} (hx : ∀ i, 0 ≤ x i) {v : V} (hleg : (G.degree v : ℤ) ≤ x v) :
    ∀ i, 0 ≤ fire G x v i := by
  intro i
  unfold fire
  by_cases hi : i = v
  · subst hi
    rw [if_pos rfl]
    split_ifs <;> linarith
  · rw [if_neg hi]
    split_ifs <;> linarith [hx i]

private lemma plays_trans {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y z : V → ℤ} {l₁ l₂ : ℕ}
    (h1 : Plays G x l₁ y) (h2 : Plays G y l₂ z) : Plays G x (l₁ + l₂) z := by
  induction h1 with
  | nil _ => simpa using h2
  | cons v hleg _ ih =>
    rw [Nat.add_right_comm]
    exact Plays.cons v hleg (ih h2)

private lemma plays_add_nonneg {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V → ℤ} {l : ℕ} (h : Plays G x l y) (z : V → ℤ) (hz : ∀ i, 0 ≤ z i) :
    Plays G (fun i => x i + z i) l (fun i => y i + z i) := by
  induction h with
  | nil _ => exact Plays.nil _
  | @cons x' y' l' v hleg _ ih =>
    have hleg' : (G.degree v : ℤ) ≤ x' v + z v := by linarith [hz v]
    have hfire : fire G (fun i => x' i + z i) v = fun i => fire G x' v i + z i := by
      ext u
      unfold fire
      ring
    refine Plays.cons v hleg' ?_
    rw [hfire]
    exact ih

private lemma star_greatest (k : ℕ) :
    IsGreatest (lengths (SimpleGraph.starGraph (0 : Fin (k + 2))) k) k := by
  let S := SimpleGraph.starGraph (0 : Fin (k + 2))
  have hdeg0 : ∀ (inst : Fintype (S.neighborSet 0)), @SimpleGraph.degree _ S 0 inst = k + 1 := by
    intro inst
    have hnf : S.neighborFinset 0 = Finset.univ.erase 0 := by
      ext u
      simp [S, SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, ne_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hdeg_leaf : ∀ (v : Fin (k + 2)) (_ : v ≠ 0) (inst : Fintype (S.neighborSet v)),
      @SimpleGraph.degree _ S v inst = 1 := by
    intro v hv inst
    have hnf : S.neighborFinset v = {0} := by
      ext u
      simp [S, SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, hv]
      aesop
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
  constructor
  · let v1 : Fin (k + 2) := ⟨1, by omega⟩
    have hv1 : v1 ≠ 0 := by
      intro h
      have hval : v1.val = (0 : Fin (k + 2)).val := congrArg Fin.val h
      change 1 = 0 at hval
      omega
    have hplay : ∀ m : ℕ, ∃ y, Plays S
        (fun i => if i = v1 then (m : ℤ) else 0) m y := by
      intro m
      induction m with
      | zero => exact ⟨_, Plays.nil _⟩
      | succ m ih =>
        obtain ⟨y, hy⟩ := ih
        have hfire : fire S (fun i => if i = v1 then ((m + 1 : ℕ) : ℤ) else 0) v1 =
            fun i => (if i = v1 then (m : ℤ) else 0) + (if i = 0 then 1 else 0) := by
          ext u
          unfold fire
          dsimp only
          rw [hdeg_leaf v1 hv1 _]
          have hadj : S.Adj v1 u ↔ u = 0 := by
            simp only [S, SimpleGraph.starGraph_adj, hv1, false_or]
            constructor
            · exact fun h => h.2
            · rintro rfl; exact ⟨hv1, rfl⟩
          simp only [hadj]
          split_ifs with h1 h2
          · exact absurd (h1.symm.trans h2) hv1
          · push_cast; ring
          · ring
          · ring
        refine ⟨fun i => y i + (if i = 0 then 1 else 0),
          Plays.cons (G := S) v1 (by rw [if_pos rfl, hdeg_leaf v1 hv1 _]; omega) ?_⟩
        rw [hfire]
        exact plays_add_nonneg hy (fun i => if i = 0 then 1 else 0)
          (fun i => by split_ifs <;> omega)
    obtain ⟨y, hy⟩ := hplay k
    refine ⟨fun i => if i = v1 then (k : ℤ) else 0, y,
      fun i => by dsimp only; split_ifs <;> omega, ?_, hy⟩
    simp
  · rintro l ⟨x, y, hx, hsum, hplay⟩
    have hstep : ∀ {x y : Fin (k + 2) → ℤ} {l : ℕ},
        Plays S x l y → (∀ i, 0 ≤ x i) → (∑ i, x i = (k : ℤ)) →
        (l : ℤ) + x 0 ≤ y 0 ∧ ∀ i, 0 ≤ y i ∧ ∑ i, y i = (k : ℤ) := by
      intro x y l hpl
      induction hpl with
      | nil x =>
        intro hx hsum
        exact ⟨by simp, fun i => ⟨hx i, hsum⟩⟩
      | @cons x y l v hleg tail ih =>
        intro hx hsum
        have hv0 : v ≠ 0 := by
          intro hv
          subst hv
          have hx0 : x 0 ≤ ∑ i, x i :=
            Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ 0)
          rw [hdeg0 _] at hleg
          omega
        have hfx : ∀ i, 0 ≤ fire S x v i := fire_nonneg S hx hleg
        have hfsum : ∑ i, fire S x v i = (k : ℤ) := by rw [fire_sum, hsum]
        have h0inc : fire S x v 0 = x 0 + 1 := by
          unfold fire
          have hadj : S.Adj v 0 := by
            rw [SimpleGraph.starGraph_adj]
            exact ⟨hv0, Or.inr rfl⟩
          rw [if_neg hv0.symm, if_pos hadj]
          ring
        obtain ⟨hih1, hih2⟩ := ih hfx hfsum
        rw [h0inc] at hih1
        refine ⟨by push_cast; linarith, hih2⟩
    obtain ⟨h1, h2⟩ := hstep hplay hx hsum
    have hy0 : y 0 ≤ ∑ i, y i :=
      Finset.single_le_sum (fun i _ => (h2 i).1) (Finset.mem_univ 0)
    have hysum : ∑ i, y i = (k : ℤ) := (h2 0).2
    have hx0 : 0 ≤ x 0 := hx 0
    omega

private lemma path_lower_aux (N : ℕ) (hN : 2 ≤ N) :
    ∀ m : ℕ, m + 2 ≤ N →
      Plays (SimpleGraph.pathGraph N)
        (fun i : Fin N => if i.val = 0 then (m : ℤ) else 0)
        ((m + 2).choose 3)
        (fun i : Fin N => if 1 ≤ i.val ∧ i.val ≤ m then 1 else 0) := by
  let P := SimpleGraph.pathGraph N
  have hdeg0 : P.degree ⟨0, by omega⟩ = 1 := by
    have hnf : P.neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
        Fin.ext_iff, P]
      omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
  have hdeg_int : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 < N), P.degree ⟨j, by omega⟩ = 2 := by
    intro j hj1 hj2
    have hnf : P.neighborFinset ⟨j, by omega⟩ = {⟨j - 1, by omega⟩, ⟨j + 1, by omega⟩} := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, P]
      omega
    have hne : (⟨j - 1, by omega⟩ : Fin N) ≠ ⟨j + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_pair hne]
  have hsweep : ∀ (r : ℕ) (hr : r + 1 < N) (base : Fin N → ℤ),
      (∀ i : Fin N, i.val ≤ r → 1 ≤ base i) →
      Plays P base (r + 1)
        (fun i : Fin N =>
          base i - (if i.val = r then 1 else 0) + (if i.val = r + 1 then 1 else 0)) := by
    intro r
    induction r with
    | zero =>
      intro hr base hbase
      have hleg : (P.degree ⟨0, by omega⟩ : ℤ) ≤ base ⟨0, by omega⟩ := by
        rw [hdeg0]; exact hbase ⟨0, by omega⟩ le_rfl
      have hfire : fire P base ⟨0, by omega⟩ =
          fun i : Fin N =>
            base i - (if i.val = 0 then 1 else 0) + (if i.val = 1 then 1 else 0) := by
        ext i
        unfold fire
        have h1 : (i = ⟨0, by omega⟩) ↔ i.val = 0 := Fin.ext_iff
        have h2 : P.Adj ⟨0, by omega⟩ i ↔ i.val = 1 := by
          simp only [P, SimpleGraph.pathGraph_adj]; omega
        rw [hdeg0]
        simp only [h1, h2]
        norm_num
      refine Plays.cons ⟨0, by omega⟩ hleg ?_
      rw [hfire]
      exact Plays.nil _
    | succ r ih =>
      intro hr base hbase
      have hprev := ih (by omega) base (fun i hi => hbase i (by omega))
      let mid : Fin N → ℤ := fun i =>
        base i - (if i.val = r then 1 else 0) + (if i.val = r + 1 then 1 else 0)
      have hleg : (P.degree ⟨r + 1, by omega⟩ : ℤ) ≤ mid ⟨r + 1, by omega⟩ := by
        rw [hdeg_int (r + 1) (by omega) hr]
        have hbr : 1 ≤ base ⟨r + 1, by omega⟩ := hbase ⟨r + 1, by omega⟩ le_rfl
        simp only [mid]
        split_ifs <;> omega
      have hfire : fire P mid ⟨r + 1, by omega⟩ =
          fun i : Fin N =>
            base i - (if i.val = r + 1 then 1 else 0) + (if i.val = r + 2 then 1 else 0) := by
        ext i
        unfold fire
        rw [hdeg_int (r + 1) (by omega) hr]
        have h1 : (i = ⟨r + 1, by omega⟩) ↔ i.val = r + 1 := Fin.ext_iff
        have h2 : P.Adj ⟨r + 1, by omega⟩ i ↔ i.val = r ∨ i.val = r + 2 := by
          simp only [P, SimpleGraph.pathGraph_adj]; omega
        simp only [mid, h1, h2]
        split_ifs <;> omega
      refine plays_trans hprev ?_
      refine Plays.cons ⟨r + 1, by omega⟩ hleg ?_
      rw [hfire]
      exact Plays.nil _
  have hshift_all : ∀ (m : ℕ) (hm : m + 1 < N),
      Plays P
        (fun i : Fin N => if i.val ≤ m then 1 else 0)
        ((m + 2).choose 2)
        (fun i : Fin N => if 1 ≤ i.val ∧ i.val ≤ m + 1 then 1 else 0) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h := hsweep 0 hm (fun i : Fin N => if i.val ≤ 0 then 1 else 0) (fun i hi => by simp [hi])
      have hcho : (0 + 2).choose 2 = 1 := rfl
      rw [hcho]
      have hend : (fun i : Fin N =>
          (if i.val ≤ 0 then (1 : ℤ) else 0) - (if i.val = 0 then 1 else 0) +
            (if i.val = 1 then 1 else 0)) =
          fun i : Fin N => if 1 ≤ i.val ∧ i.val ≤ 1 then 1 else 0 := by
        ext i; split_ifs <;> omega
      rw [← hend]
      exact h
    | succ m ih =>
      intro hm
      have h1 := hsweep (m + 1) hm
        (fun i : Fin N => if i.val ≤ m + 1 then 1 else 0)
        (fun i hi => by simp [hi])
      have hmid : (fun i : Fin N =>
          (if i.val ≤ m + 1 then (1 : ℤ) else 0) -
          (if i.val = m + 1 then 1 else 0) + (if i.val = m + 2 then 1 else 0)) =
          fun i : Fin N =>
            (if i.val ≤ m then (1 : ℤ) else 0) + (if i.val = m + 2 then 1 else 0) := by
        ext i
        split_ifs <;> omega
      rw [hmid] at h1
      have h2 := plays_add_nonneg (ih (by omega))
        (fun i : Fin N => if i.val = m + 2 then (1 : ℤ) else 0)
        (fun i => by split_ifs <;> omega)
      have hcomb := plays_trans h1 h2
      have hlen : m + 2 + (m + 2).choose 2 = (m + 3).choose 2 := by
        rw [Nat.choose_succ_succ (m + 2) 1, Nat.choose_one_right]
      rw [show m + 1 + 1 = m + 2 by omega, hlen] at hcomb
      have hend : (fun i : Fin N =>
          (if 1 ≤ i.val ∧ i.val ≤ m + 1 then (1 : ℤ) else 0) +
            (if i.val = m + 2 then 1 else 0)) =
          fun i : Fin N => if 1 ≤ i.val ∧ i.val ≤ m + 1 + 1 then 1 else 0 := by
        ext i; split_ifs <;> omega
      rw [hend] at hcomb
      exact hcomb
  intro m
  induction m with
  | zero =>
    intro _
    have h0 : (fun i : Fin N => if i.val = 0 then ((0 : ℕ) : ℤ) else 0) =
        (fun i : Fin N => if 1 ≤ i.val ∧ i.val ≤ 0 then 1 else 0) := by
      ext i; simp only [Nat.cast_zero]; split_ifs <;> omega
    rw [h0]
    exact Plays.nil _
  | succ m ih =>
    intro hm
    have h1 := plays_add_nonneg (ih (by omega))
      (fun i : Fin N => if i.val = 0 then (1 : ℤ) else 0)
      (fun i => by split_ifs <;> omega)
    have hinit : (fun i : Fin N =>
        (if i.val = 0 then (m : ℤ) else 0) + (if i.val = 0 then 1 else 0)) =
        fun i : Fin N => if i.val = 0 then ((m + 1 : ℕ) : ℤ) else 0 := by
      ext i; by_cases h : i.val = 0 <;> simp [h]
    have hmid : (fun i : Fin N =>
        (if 1 ≤ i.val ∧ i.val ≤ m then (1 : ℤ) else 0) + (if i.val = 0 then 1 else 0)) =
        fun i : Fin N => if i.val ≤ m then 1 else 0 := by
      ext i; split_ifs <;> omega
    rw [hinit, hmid] at h1
    have h2 := hshift_all m (by omega)
    have hcomb := plays_trans h1 h2
    have hcho : (m + 2).choose 3 + (m + 2).choose 2 = (m + 3).choose 3 := by
      rw [Nat.choose_succ_succ (m + 2) 2]
      ring
    rw [hcho] at hcomb
    exact hcomb

private lemma plays_firing_data {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V → ℤ} {l : ℕ} (hplay : Plays G x l y) (hx : ∀ i, 0 ≤ x i) :
    (∀ i, 0 ≤ y i) ∧
    (∑ i, y i = ∑ i, x i) ∧
    ∃ c t : V → ℕ,
      (∑ v, c v = l) ∧
      (∀ v, t v = 0 ↔ c v = 0) ∧
      (∀ u v, u ≠ v → t u ≠ 0 → t u ≠ t v) ∧
      (∀ v, y v = x v - (G.degree v : ℤ) * c v + ∑ u ∈ G.neighborFinset v, (c u : ℤ)) ∧
      (∀ v, (((G.neighborFinset v).filter (fun u => t v < t u)).card : ℤ) ≤ y v) := by
  induction hplay with
  | nil x =>
    refine ⟨hx, rfl, fun _ => 0, fun _ => 0, by simp, fun _ => Iff.rfl,
      fun _ _ _ h => absurd rfl h, fun v => by simp, fun v => ?_⟩
    simpa using hx v
  | @cons x y l v hleg tail ih =>
    have hfx : ∀ i, 0 ≤ fire G x v i := fire_nonneg G hx hleg
    obtain ⟨hy, hysum, c', t', hcsum, htc', htdist', hlap', hbound'⟩ := ih hfx
    refine ⟨hy, hysum.trans (fire_sum G x v),
      fun u => c' u + (if u = v then 1 else 0),
      fun u => if 0 < t' u then t' u + 1 else if u = v then 1 else 0,
      ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcsum]
    · intro u
      dsimp only
      by_cases htu : 0 < t' u
      · rw [if_pos htu]
        have hcu : c' u ≠ 0 := fun hc => by have := (htc' u).mpr hc; omega
        exact iff_of_false (by omega) (by intro h; omega)
      · rw [if_neg htu]
        have hcu : c' u = 0 := (htc' u).mp (by omega)
        rw [hcu]
        split_ifs <;> simp
    · intro u w huw hu0
      dsimp only at hu0 ⊢
      by_cases h1 : 0 < t' u
      · rw [if_pos h1] at hu0 ⊢
        by_cases h2 : 0 < t' w
        · rw [if_pos h2]
          have := htdist' u w huw (by omega)
          omega
        · rw [if_neg h2]
          split_ifs <;> omega
      · rw [if_neg h1] at hu0 ⊢
        by_cases h3 : u = v
        · rw [if_pos h3] at hu0 ⊢
          have h4 : w ≠ v := fun hw => huw (h3.trans hw.symm)
          rw [if_neg h4]
          split_ifs <;> omega
        · rw [if_neg h3] at hu0
          exact absurd rfl hu0
    · intro u
      dsimp only
      have hl := hlap' u
      unfold fire at hl
      have hsum_nb : (∑ w ∈ G.neighborFinset u, ((c' w + if w = v then 1 else 0 : ℕ) : ℤ)) =
          (∑ w ∈ G.neighborFinset u, (c' w : ℤ)) + (if G.Adj v u then 1 else 0) := by
        simp only [Nat.cast_add, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        congr 1
        rw [Finset.sum_ite_eq']
        simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
      rw [hsum_nb]
      by_cases huv : u = v
      · subst huv
        rw [if_pos rfl] at hl ⊢
        push_cast
        linarith
      · rw [if_neg huv] at hl ⊢
        push_cast
        linarith
    · intro u
      by_cases htu : 0 < t' u
      · have hfilt : (G.neighborFinset u).filter
            (fun w => (if 0 < t' u then t' u + 1 else if u = v then 1 else 0) <
              (if 0 < t' w then t' w + 1 else if w = v then 1 else 0)) =
            (G.neighborFinset u).filter (fun w => t' u < t' w) := by
          ext w
          simp only [Finset.mem_filter, if_pos htu]
          constructor <;> intro ⟨hw, hlt⟩ <;> refine ⟨hw, ?_⟩
          · split_ifs at hlt <;> omega
          · rw [if_pos (by omega : 0 < t' w)]; omega
        rw [hfilt]
        exact hbound' u
      · have htu0 : t' u = 0 := by omega
        have hcu0 : c' u = 0 := (htc' u).mp htu0
        have hl := hlap' u
        rw [hcu0, Nat.cast_zero, mul_zero, sub_zero] at hl
        by_cases huv : u = v
        · subst huv
          have hfxv : 0 ≤ fire G x u u := hfx u
          have hfilt : (G.neighborFinset u).filter
              (fun w => (if 0 < t' u then t' u + 1 else if u = u then 1 else 0) <
                (if 0 < t' w then t' w + 1 else if w = u then 1 else 0)) =
              (G.neighborFinset u).filter (fun w => 0 < t' w) := by
            ext w
            simp only [Finset.mem_filter, if_neg htu, ↓reduceIte]
            constructor <;> intro ⟨hw, hlt⟩ <;> refine ⟨hw, ?_⟩
            · split_ifs at hlt <;> omega
            · rw [if_pos hlt]; omega
          rw [hfilt, hl]
          have hcard_le : (((G.neighborFinset u).filter (fun w => 0 < t' w)).card : ℤ) ≤
              ∑ w ∈ G.neighborFinset u, (c' w : ℤ) := by
            calc (((G.neighborFinset u).filter (fun w => 0 < t' w)).card : ℤ)
                = ∑ _w ∈ (G.neighborFinset u).filter (fun w => 0 < t' w), (1 : ℤ) := by simp
              _ ≤ ∑ w ∈ (G.neighborFinset u).filter (fun w => 0 < t' w), (c' w : ℤ) := by
                  refine Finset.sum_le_sum fun w hw => ?_
                  rw [Finset.mem_filter] at hw
                  have hcw : c' w ≠ 0 := fun h0 => by have := (htc' w).mpr h0; omega
                  omega
              _ ≤ ∑ w ∈ G.neighborFinset u, (c' w : ℤ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by omega
          linarith
        · have hfilt : (G.neighborFinset u).filter
              (fun w => (if 0 < t' u then t' u + 1 else if u = v then 1 else 0) <
                (if 0 < t' w then t' w + 1 else if w = v then 1 else 0)) =
              (G.neighborFinset u).filter (fun w => 0 < t' w ∨ w = v) := by
            ext w
            simp only [Finset.mem_filter, if_neg htu, if_neg huv]
            constructor <;> intro ⟨hw, hlt⟩ <;> refine ⟨hw, ?_⟩
            · split_ifs at hlt with h1 h2
              · left; exact h1
              · right; exact h2
              · omega
            · rcases hlt with h | rfl
              · rw [if_pos h]; omega
              · by_cases h1 : 0 < t' w <;> simp [h1]
          rw [hfilt, hl]
          unfold fire
          rw [if_neg huv, sub_zero]
          have hcard_le : (((G.neighborFinset u).filter (fun w => 0 < t' w ∨ w = v)).card : ℤ) ≤
              (if G.Adj v u then (1 : ℤ) else 0) + ∑ w ∈ G.neighborFinset u, (c' w : ℤ) := by
            have hsub_card :
                ((G.neighborFinset u).filter (fun w => 0 < t' w ∨ w = v)).card ≤
                ((G.neighborFinset u).filter (fun w => 0 < t' w)).card +
                  (if G.Adj v u then 1 else 0) := by
              by_cases hadj : G.Adj v u
              · rw [if_pos hadj]
                have hinc : (G.neighborFinset u).filter (fun w => 0 < t' w ∨ w = v) ⊆
                    insert v ((G.neighborFinset u).filter (fun w => 0 < t' w)) := by
                  intro w hw
                  simp only [Finset.mem_filter, Finset.mem_insert] at hw ⊢
                  rcases hw.2 with h | rfl
                  · right; exact ⟨hw.1, h⟩
                  · left; rfl
                exact le_trans (Finset.card_le_card hinc) (Finset.card_insert_le _ _)
              · rw [if_neg hadj, add_zero]
                refine Finset.card_le_card fun w hw => ?_
                simp only [Finset.mem_filter] at hw ⊢
                refine ⟨hw.1, hw.2.resolve_right fun h => hadj ?_⟩
                subst h
                exact (SimpleGraph.mem_neighborFinset G u w).mp hw.1 |>.symm
            have hsum_ge : (((G.neighborFinset u).filter (fun w => 0 < t' w)).card : ℤ) ≤
                ∑ w ∈ G.neighborFinset u, (c' w : ℤ) := by
              calc (((G.neighborFinset u).filter (fun w => 0 < t' w)).card : ℤ)
                  = ∑ _w ∈ (G.neighborFinset u).filter (fun w => 0 < t' w), (1 : ℤ) := by simp
                _ ≤ ∑ w ∈ (G.neighborFinset u).filter (fun w => 0 < t' w), (c' w : ℤ) := by
                    refine Finset.sum_le_sum fun w hw => ?_
                    rw [Finset.mem_filter] at hw
                    have hcw : c' w ≠ 0 := fun h0 => by have := (htc' w).mpr h0; omega
                    omega
                _ ≤ ∑ w ∈ G.neighborFinset u, (c' w : ℤ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by omega
            have hsub_int : (((G.neighborFinset u).filter (fun w => 0 < t' w ∨ w = v)).card : ℤ) ≤
                (((G.neighborFinset u).filter (fun w => 0 < t' w)).card : ℤ) +
                (if G.Adj v u then 1 else 0) := by
              split_ifs at hsub_card ⊢ <;> omega
            linarith
          linarith [hx u]

private lemma six_mul_choose_three (m : ℕ) :
    6 * (m + 2).choose 3 = m * (m + 1) * (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.choose_succ_succ (m + 2) 2, mul_add, ih]
    have h2 : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
      clear ih
      induction m with
      | zero => decide
      | succ j ihj =>
        rw [Nat.choose_succ_succ (j + 2) 1, Nat.choose_one_right, mul_add, ihj]
        ring
    linarith

private lemma three_mul_sum_succ_mul (L : ℕ) :
    3 * ∑ j ∈ Finset.range L, (j + 1) * (j + 2) = L * (L + 1) * (L + 2) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma path_laplacian_pair {N : ℕ} (c : Fin N → ℕ) (w : Fin N → ℤ) :
    ∑ i : Fin N, w i *
      (((SimpleGraph.pathGraph N).degree i : ℤ) * (c i : ℤ) -
        ∑ u ∈ (SimpleGraph.pathGraph N).neighborFinset i, (c u : ℤ)) =
    ∑ i : Fin N, (c i : ℤ) *
      (((SimpleGraph.pathGraph N).degree i : ℤ) * w i -
        ∑ u ∈ (SimpleGraph.pathGraph N).neighborFinset i, w u) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by ring
  · simp only [Finset.mul_sum]
    have h1 : ∀ i : Fin N,
        (∑ u ∈ (SimpleGraph.pathGraph N).neighborFinset i, w i * (c u : ℤ)) =
        ∑ u : Fin N, if (SimpleGraph.pathGraph N).Adj i u then w i * (c u : ℤ) else 0 := by
      intro i
      rw [← Finset.sum_filter]
      congr 1
      ext u
      simp [SimpleGraph.mem_neighborFinset]
    have h2 : ∀ i : Fin N,
        (∑ u ∈ (SimpleGraph.pathGraph N).neighborFinset i, (c i : ℤ) * w u) =
        ∑ u : Fin N, if (SimpleGraph.pathGraph N).Adj i u then (c i : ℤ) * w u else 0 := by
      intro i
      rw [← Finset.sum_filter]
      congr 1
      ext u
      simp [SimpleGraph.mem_neighborFinset]
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
    rw [SimpleGraph.adj_comm]
    split_ifs <;> ring

private lemma path_sum_deg_edges_eq {N : ℕ} (t : Fin N → ℕ) (w : Fin N → ℤ) :
    ∑ i : Fin N, w i *
      ((((SimpleGraph.pathGraph N).neighborFinset i).filter (fun u => t i < t u)).card : ℤ) =
    ∑ j ∈ Finset.range (N - 1),
      if h : j + 1 < N then
        (if t ⟨j, by omega⟩ < t ⟨j + 1, h⟩ then w ⟨j, by omega⟩ else 0) +
        (if t ⟨j + 1, h⟩ < t ⟨j, by omega⟩ then w ⟨j + 1, h⟩ else 0)
      else 0 := by
  have hcard : ∀ i : Fin N,
      ((((SimpleGraph.pathGraph N).neighborFinset i).filter (fun u => t i < t u)).card : ℤ) =
      ∑ u : Fin N, if (SimpleGraph.pathGraph N).Adj i u ∧ t i < t u then (1 : ℤ) else 0 := by
    intro i
    rw [Finset.sum_boole]
    norm_cast
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  simp_rw [hcard, Finset.mul_sum]
  have hrw : (∑ i : Fin N, ∑ u : Fin N,
      w i * if (SimpleGraph.pathGraph N).Adj i u ∧ t i < t u then (1 : ℤ) else 0) =
      (∑ i : Fin N, ∑ u : Fin N, if u.val = i.val + 1 ∧ t i < t u then w i else 0) +
      (∑ i : Fin N, ∑ u : Fin N, if i.val = u.val + 1 ∧ t i < t u then w i else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [SimpleGraph.pathGraph_adj]
    by_cases hlt : t i < t u
    · simp only [hlt, and_true]
      split_ifs <;> omega
    · simp only [hlt, and_false, ↓reduceIte, mul_zero, add_zero]
  rw [hrw]
  have hsum1 : (∑ i : Fin N, ∑ u : Fin N, if u.val = i.val + 1 ∧ t i < t u then w i else 0) =
      ∑ j ∈ Finset.range (N - 1),
        if h : j + 1 < N then
          if t ⟨j, by omega⟩ < t ⟨j + 1, h⟩ then w ⟨j, by omega⟩ else 0
        else 0 := by
    rw [fin_sum_eq_range]
    cases N with
    | zero => simp
    | succ M =>
      rw [Nat.add_sub_cancel, Finset.sum_range_succ]
      have hlast : (if hj : M < M + 1 then
          ∑ u : Fin (M + 1), if u.val = M + 1 ∧ t ⟨M, hj⟩ < t u then w ⟨M, hj⟩ else 0 else 0) = 0 := by
        rw [dif_pos (by omega)]
        refine Finset.sum_eq_zero fun u _ => if_neg (by omega)
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [dif_pos (by omega : j < M + 1), dif_pos (by omega : j + 1 < M + 1)]
      rw [Finset.sum_eq_single (⟨j + 1, by omega⟩ : Fin (M + 1))]
      · simp
      · intro u _ hu
        have hne : u.val ≠ j + 1 := fun h => hu (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hsum2 : (∑ i : Fin N, ∑ u : Fin N, if i.val = u.val + 1 ∧ t i < t u then w i else 0) =
      ∑ j ∈ Finset.range (N - 1),
        if h : j + 1 < N then
          if t ⟨j + 1, h⟩ < t ⟨j, by omega⟩ then w ⟨j + 1, h⟩ else 0
        else 0 := by
    rw [Finset.sum_comm, fin_sum_eq_range]
    cases N with
    | zero => simp
    | succ M =>
      rw [Nat.add_sub_cancel, Finset.sum_range_succ]
      have hlast : (if hj : M < M + 1 then
          ∑ i : Fin (M + 1), if i.val = M + 1 ∧ t i < t ⟨M, hj⟩ then w i else 0 else 0) = 0 := by
        rw [dif_pos (by omega)]
        refine Finset.sum_eq_zero fun i _ => if_neg (by omega)
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [dif_pos (by omega : j < M + 1), dif_pos (by omega : j + 1 < M + 1)]
      rw [Finset.sum_eq_single (⟨j + 1, by omega⟩ : Fin (M + 1))]
      · simp
      · intro i _ hi
        have hne : i.val ≠ j + 1 := fun h => hi (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h1 : j + 1 < N := by omega
  simp only [dif_pos h1]

private lemma path_sum_deg_edges {N : ℕ} (c t : Fin N → ℕ)
    (htc : ∀ i, t i = 0 ↔ c i = 0)
    (w : Fin N → ℤ) (hw_nn : ∀ i : Fin N, 0 ≤ w i)
    (hw_mono : ∀ i j : Fin N, i.val ≤ j.val → w i ≤ w j) :
    ∑ i : Fin N, w i *
      ((((SimpleGraph.pathGraph N).neighborFinset i).filter (fun u => t i < t u)).card : ℤ) ≤
    ∑ j ∈ Finset.range (N - 1),
      if h : j + 1 < N then
        if 0 < c ⟨j, by omega⟩ ∨ 0 < c ⟨j + 1, h⟩ then w ⟨j + 1, h⟩ else 0
      else 0 := by
  rw [path_sum_deg_edges_eq]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h1 : j + 1 < N := by omega
  rw [dif_pos h1]
  have hwle : w ⟨j, by omega⟩ ≤ w ⟨j + 1, h1⟩ := hw_mono _ _ (by dsimp only; omega)
  have hwnn : 0 ≤ w ⟨j + 1, h1⟩ := hw_nn ⟨j + 1, h1⟩
  have htc1 := htc ⟨j, by omega⟩
  have htc2 := htc ⟨j + 1, h1⟩
  split_ifs <;> first | linarith | omega

private lemma path_sum_active_edges_eq {N : ℕ} (c t : Fin N → ℕ)
    (htc : ∀ i, t i = 0 ↔ c i = 0)
    (htdist : ∀ i j, i ≠ j → t i ≠ 0 → t i ≠ t j) :
    (∑ i : Fin N,
      ((((SimpleGraph.pathGraph N).neighborFinset i).filter (fun u => t i < t u)).card : ℤ)) =
    ∑ j ∈ Finset.range (N - 1),
      if h : j + 1 < N then
        if 0 < c ⟨j, by omega⟩ ∨ 0 < c ⟨j + 1, h⟩ then (1 : ℤ) else 0
      else 0 := by
  have h := path_sum_deg_edges_eq t (fun _ => (1 : ℤ))
  simp only [one_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h1 : j + 1 < N := by omega
  rw [dif_pos h1]
  have hne : (⟨j, by omega⟩ : Fin N) ≠ ⟨j + 1, h1⟩ := by
    intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
  have htc1 := htc ⟨j, by omega⟩
  have htc2 := htc ⟨j + 1, h1⟩
  have htd := htdist ⟨j, by omega⟩ ⟨j + 1, h1⟩ hne
  split_ifs <;> omega

private lemma path_degree_eq {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    (SimpleGraph.pathGraph N).degree i =
      if i.val = 0 ∨ i.val + 1 = N then 1 else 2 := by
  by_cases h0 : i.val = 0
  · rw [if_pos (Or.inl h0)]
    have hnf : (SimpleGraph.pathGraph N).neighborFinset i = {⟨1, by omega⟩} := by
      ext u; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
  · by_cases hlast : i.val + 1 = N
    · rw [if_pos (Or.inr hlast)]
      have hnf : (SimpleGraph.pathGraph N).neighborFinset i = {⟨N - 2, by omega⟩} := by
        ext u; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
    · rw [if_neg (by tauto)]
      have hnf : (SimpleGraph.pathGraph N).neighborFinset i =
          {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
        ext u; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      have hne : (⟨i.val - 1, by omega⟩ : Fin N) ≠ ⟨i.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_pair hne]

private lemma path_neighbor_sum {N : ℕ} (hN : 2 ≤ N) (f : Fin N → ℤ) (i : Fin N) :
    (∑ u ∈ (SimpleGraph.pathGraph N).neighborFinset i, f u) =
      (if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0) +
      (if h : i.val + 1 < N then f ⟨i.val + 1, h⟩ else 0) := by
  by_cases h0 : i.val = 0
  · have hnf : (SimpleGraph.pathGraph N).neighborFinset i = {⟨1, by omega⟩} := by
      ext u; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hnf, Finset.sum_singleton, dif_neg (by omega), zero_add, dif_pos (by omega)]
    congr 1; apply Fin.ext; dsimp only; omega
  · by_cases hlast : i.val + 1 = N
    · have hnf : (SimpleGraph.pathGraph N).neighborFinset i = {⟨i.val - 1, by omega⟩} := by
        ext u; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hnf, Finset.sum_singleton, dif_pos (by omega), dif_neg (by omega), add_zero]
    · have hnf : (SimpleGraph.pathGraph N).neighborFinset i =
          {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
        ext u; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      have hne : (⟨i.val - 1, by omega⟩ : Fin N) ≠ ⟨i.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      rw [hnf, Finset.sum_pair hne, dif_pos (by omega), dif_pos (by omega)]

private lemma path_right_zero_bound {N : ℕ} (hN : 2 ≤ N) (c t : Fin N → ℕ) (x y : Fin N → ℤ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (htc : ∀ i, t i = 0 ↔ c i = 0)
    (htdist : ∀ i j, i ≠ j → t i ≠ 0 → t i ≠ t j)
    (hlap : ∀ i, y i = x i - ((SimpleGraph.pathGraph N).degree i : ℤ) * c i +
      ∑ u ∈ (SimpleGraph.pathGraph N).neighborFinset i, (c u : ℤ))
    (hbound : ∀ i, (((SimpleGraph.pathGraph N).neighborFinset i).filter (fun u => t i < t u)).card ≤ y i)
    (hlast0 : c ⟨N - 1, by omega⟩ = 0)
    (hpos : ∀ i : Fin N, i.val + 1 < N → 0 < c i) :
    6 * (∑ i : Fin N, (c i : ℤ)) ≤
      (∑ i : Fin N, y i) * ((∑ i : Fin N, y i) + 1) * ((∑ i : Fin N, y i) + 2) := by
  let L : ℕ := N - 1
  set K : ℤ := ∑ i : Fin N, y i
  let d : Fin N → ℤ := fun i =>
    (((SimpleGraph.pathGraph N).neighborFinset i).filter (fun u => t i < t u)).card
  have hd_le_y : ∀ i, d i ≤ y i := hbound
  have hd_sum : ∑ i : Fin N, d i = (L : ℤ) := by
    rw [path_sum_active_edges_eq c t htc htdist]
    have hall : ∀ j ∈ Finset.range (N - 1),
        (if h : j + 1 < N then
          if 0 < c ⟨j, by omega⟩ ∨ 0 < c ⟨j + 1, h⟩ then (1 : ℤ) else 0
        else 0) = 1 := by
      intro j hj; rw [Finset.mem_range] at hj
      have hj1 : j + 1 < N := by omega
      rw [dif_pos hj1, if_pos (Or.inl (hpos ⟨j, by omega⟩ hj1))]
    rw [Finset.sum_congr rfl hall]
    simp [L]
  have hL_le_K : (L : ℤ) ≤ K := by
    rw [← hd_sum]
    exact Finset.sum_le_sum fun i _ => hd_le_y i
  let w : Fin N → ℤ := fun i => (i.val : ℤ) * ((i.val : ℤ) + 1)
  have hw_nn : ∀ i : Fin N, 0 ≤ w i := fun i => by
    dsimp only [w]; positivity
  have hw_mono : ∀ i j : Fin N, i.val ≤ j.val → w i ≤ w j := fun i j hij => by
    dsimp only [w]
    have hij' : (i.val : ℤ) ≤ (j.val : ℤ) := Int.ofNat_le.mpr hij
    nlinarith
  have hw_le_L : ∀ i : Fin N, w i ≤ (L : ℤ) * ((L : ℤ) + 1) := fun i => by
    have : i.val ≤ L := by omega
    exact hw_mono i ⟨L, by omega⟩ this
  have hpot : 2 * (∑ i : Fin N, (c i : ℤ)) = ∑ i : Fin N, w i * (y i - x i) := by
    have hdiff : ∀ i : Fin N, w i * (y i - x i) =
        -(w i * (((SimpleGraph.pathGraph N).degree i : ℤ) * (c i : ℤ) -
          ∑ u ∈ (SimpleGraph.pathGraph N).neighborFinset i, (c u : ℤ))) := by
      intro i; rw [hlap i]; ring
    simp_rw [hdiff, Finset.sum_neg_distrib, path_laplacian_pair]
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hlast : i.val + 1 = N
    · have hi : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi, hlast0]
      simp
    · rw [path_degree_eq hN i, path_neighbor_sum hN w i]
      by_cases h0 : i.val = 0
      · rw [if_pos (Or.inl h0), dif_neg (by omega), dif_pos (by omega)]
        simp only [w, h0]
        ring
      · rw [if_neg (by tauto), dif_pos (by omega), dif_pos (by omega)]
        simp only [w]
        have hsub : ((i.val - 1 : ℕ) : ℤ) = (i.val : ℤ) - 1 := by omega
        push_cast
        rw [hsub]
        ring
  have hpot_le : 2 * (∑ i : Fin N, (c i : ℤ)) ≤ ∑ i : Fin N, w i * y i := by
    rw [hpot]
    refine Finset.sum_le_sum fun i _ => ?_
    have : 0 ≤ w i * x i := mul_nonneg (hw_nn i) (hx i)
    linarith
  have hwd_le : ∑ i : Fin N, w i * d i ≤ ∑ j ∈ Finset.range L, ((j : ℤ) + 1) * ((j : ℤ) + 2) := by
    have h1 := path_sum_deg_edges c t htc w hw_nn hw_mono
    refine le_trans h1 ?_
    refine le_of_eq (Finset.sum_congr rfl fun j hj => ?_)
    rw [Finset.mem_range] at hj
    have hj1 : j + 1 < N := by omega
    rw [dif_pos hj1, if_pos (Or.inl (hpos ⟨j, by omega⟩ hj1))]
    simp only [w]
    push_cast
    ring
  have h3wd : 3 * ∑ i : Fin N, w i * d i ≤ (L : ℤ) * ((L : ℤ) + 1) * ((L : ℤ) + 2) := by
    have hsum_f : 3 * ∑ j ∈ Finset.range L, ((j : ℤ) + 1) * ((j : ℤ) + 2) =
        (L : ℤ) * ((L : ℤ) + 1) * ((L : ℤ) + 2) := by
      exact_mod_cast three_mul_sum_succ_mul L
    linarith
  have hwr_le : ∑ i : Fin N, w i * (y i - d i) ≤ (L : ℤ) * ((L : ℤ) + 1) * (K - (L : ℤ)) := by
    calc ∑ i : Fin N, w i * (y i - d i)
        ≤ ∑ i : Fin N, (L : ℤ) * ((L : ℤ) + 1) * (y i - d i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw_le_L i) (by linarith [hd_le_y i])
      _ = (L : ℤ) * ((L : ℤ) + 1) * ∑ i : Fin N, (y i - d i) := by rw [← Finset.mul_sum]
      _ = (L : ℤ) * ((L : ℤ) + 1) * (K - (L : ℤ)) := by
          rw [Finset.sum_sub_distrib, hd_sum]
  have hsplit : ∑ i : Fin N, w i * y i =
      (∑ i : Fin N, w i * d i) + (∑ i : Fin N, w i * (y i - d i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hpoly : (L : ℤ) * ((L : ℤ) + 1) * ((L : ℤ) + 2) +
      3 * ((L : ℤ) * ((L : ℤ) + 1) * (K - (L : ℤ))) ≤ K * (K + 1) * (K + 2) := by
    have hdiff : K * (K + 1) * (K + 2) -
        ((L : ℤ) * ((L : ℤ) + 1) * ((L : ℤ) + 2) +
          3 * ((L : ℤ) * ((L : ℤ) + 1) * (K - (L : ℤ)))) =
        (K - (L : ℤ)) ^ 2 * (K + 2 * (L : ℤ)) + (K - (L : ℤ)) * (3 * K + 2) := by ring
    have hK_nn : 0 ≤ K := Finset.sum_nonneg fun i _ => hy i
    have hL_nn : (0 : ℤ) ≤ L := Nat.cast_nonneg L
    have ht1 : 0 ≤ (K - (L : ℤ)) ^ 2 * (K + 2 * (L : ℤ)) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have ht2 : 0 ≤ (K - (L : ℤ)) * (3 * K + 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

private lemma path_firing_bound : ∀ N : ℕ, 1 ≤ N →
    ∀ (c t : Fin N → ℕ) (x y : Fin N → ℤ),
      (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      (∀ i, t i = 0 ↔ c i = 0) →
      (∀ i j, i ≠ j → t i ≠ 0 → t i ≠ t j) →
      (∀ i, y i = x i - ((SimpleGraph.pathGraph N).degree i : ℤ) * c i +
        ∑ u ∈ (SimpleGraph.pathGraph N).neighborFinset i, (c u : ℤ)) →
      (∀ i, (((SimpleGraph.pathGraph N).neighborFinset i).filter (fun u => t i < t u)).card ≤ y i) →
      (∃ i₀ : Fin N, c i₀ = 0) →
      6 * (∑ i : Fin N, (c i : ℤ)) ≤
        (∑ i : Fin N, y i) * ((∑ i : Fin N, y i) + 1) * ((∑ i : Fin N, y i) + 2) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro hN c t x y hx hy htc htdist hlap hbound ⟨i₀, hi₀⟩
    by_cases hN1 : N = 1
    · subst hN1
      have hc0 : ∀ i : Fin 1, c i = 0 := fun i => by
        have : i = i₀ := Subsingleton.elim i i₀
        rw [this, hi₀]
      simp only [hc0, Nat.cast_zero, Finset.sum_const_zero, mul_zero]
      have hK_nn : 0 ≤ ∑ i : Fin 1, y i := Finset.sum_nonneg fun i _ => hy i
      exact mul_nonneg (mul_nonneg hK_nn (by linarith)) (by linarith)
    have hN2 : 2 ≤ N := by omega
    by_cases hint : ∃ m : Fin N, 0 < m.val ∧ m.val + 1 < N ∧ c m = 0
    · obtain ⟨m, hm0, hmN, hcm⟩ := hint
      let N1 : ℕ := m.val + 1
      let N2 : ℕ := N - m.val
      have hN1_lt : N1 < N := by omega
      have hN2_lt : N2 < N := by omega
      let c1 : Fin N1 → ℕ := fun i => c ⟨i.val, by omega⟩
      let t1 : Fin N1 → ℕ := fun i => t ⟨i.val, by omega⟩
      let x1 : Fin N1 → ℤ := fun i => if i.val < m.val then x ⟨i.val, by omega⟩ else 0
      let y1 : Fin N1 → ℤ := fun i =>
        if i.val < m.val then y ⟨i.val, by omega⟩ else (c ⟨m.val - 1, by omega⟩ : ℤ)
      let c2 : Fin N2 → ℕ := fun i => c ⟨m.val + i.val, by omega⟩
      let t2 : Fin N2 → ℕ := fun i => t ⟨m.val + i.val, by omega⟩
      let x2 : Fin N2 → ℤ := fun i => if 0 < i.val then x ⟨m.val + i.val, by omega⟩ else 0
      let y2 : Fin N2 → ℤ := fun i =>
        if 0 < i.val then y ⟨m.val + i.val, by omega⟩ else (c ⟨m.val + 1, by omega⟩ : ℤ)
      have h1 : 6 * (∑ i : Fin N1, (c1 i : ℤ)) ≤
          (∑ i : Fin N1, y1 i) * ((∑ i : Fin N1, y1 i) + 1) * ((∑ i : Fin N1, y1 i) + 2) := by
        refine ih N1 hN1_lt (by omega) c1 t1 x1 y1
          (fun i => by dsimp only [x1]; split_ifs; exact hx _; omega)
          (fun i => by dsimp only [y1]; split_ifs; exact hy _; omega)
          (fun i => htc ⟨i.val, by omega⟩)
          (fun i j hij => htdist _ _ (fun h => hij (Fin.ext (by have := congrArg Fin.val h; exact this))))
          ?_ ?_ ⟨⟨m.val, by omega⟩, by simpa [c1] using hcm⟩
        · intro i
          rw [path_degree_eq (by omega) i, path_neighbor_sum (by omega) (fun u => (c1 u : ℤ)) i]
          by_cases him : i.val < m.val
          · have hlap_i := hlap ⟨i.val, by omega⟩
            rw [path_degree_eq hN2 ⟨i.val, by omega⟩,
              path_neighbor_sum hN2 (fun u => (c u : ℤ)) ⟨i.val, by omega⟩] at hlap_i
            simp only [y1, x1, c1, if_pos him] at hlap_i ⊢
            have h1' : (i.val = 0 ∨ i.val + 1 = N1) ↔ (i.val = 0 ∨ i.val + 1 = N) := by omega
            simp only [h1']
            rw [dif_pos (by omega : i.val + 1 < N1)]
            rw [dif_pos (by omega : i.val + 1 < N)] at hlap_i
            exact hlap_i
          · have him_eq : i.val = m.val := by omega
            simp only [y1, x1, if_neg him]
            have hci : c1 i = 0 := by
              have : (⟨i.val, by omega⟩ : Fin N) = m := Fin.ext him_eq
              simpa [c1, this] using hcm
            rw [hci, Nat.cast_zero, mul_zero, sub_zero, zero_add,
              dif_pos (by omega : 0 < i.val), dif_neg (by omega : ¬ i.val + 1 < N1), add_zero]
            simp only [c1, him_eq]
        · intro i
          by_cases him : i.val < m.val
          · simp only [y1, if_pos him]
            have hb := hbound ⟨i.val, by omega⟩
            refine le_trans ?_ hb
            have hle : (((SimpleGraph.pathGraph N1).neighborFinset i).filter (fun u => t1 i < t1 u)).card ≤
                (((SimpleGraph.pathGraph N).neighborFinset ⟨i.val, by omega⟩).filter
                  (fun u => t ⟨i.val, by omega⟩ < t u)).card := by
              refine Finset.card_le_card_of_injOn (fun u => ⟨u.val, by omega⟩) ?_ ?_
              · intro u hu
                simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
                  SimpleGraph.pathGraph_adj] at hu ⊢
                exact ⟨hu.1, hu.2⟩
              · intro a _ b _ hab
                have hv := congrArg Fin.val hab
                exact Fin.ext hv
            exact_mod_cast hle
          · have him_eq : i.val = m.val := by omega
            simp only [y1, if_neg him]
            have hnf : (SimpleGraph.pathGraph N1).neighborFinset i = {⟨m.val - 1, by omega⟩} := by
              ext u; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
                Finset.mem_singleton, Fin.ext_iff]; omega
            rw [hnf]
            by_cases hcprev : c ⟨m.val - 1, by omega⟩ = 0
            · have htprev : t ⟨m.val - 1, by omega⟩ = 0 := (htc _).mpr hcprev
              have htm : t1 i = 0 := (htc ⟨i.val, by omega⟩).mpr (by
                have : (⟨i.val, by omega⟩ : Fin N) = m := Fin.ext him_eq
                rwa [this])
              have hfilt : ({⟨m.val - 1, by omega⟩} : Finset (Fin N1)).filter (fun u => t1 i < t1 u) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro u hu
                rw [Finset.mem_singleton] at hu
                subst hu
                simp [t1, htprev, htm]
              rw [hfilt]; simp
            · have hcard : (({⟨m.val - 1, by omega⟩} : Finset (Fin N1)).filter
                  (fun u => t1 i < t1 u)).card ≤ 1 :=
                le_trans (Finset.card_filter_le _ _) (by simp)
              omega
      have h2 : 6 * (∑ i : Fin N2, (c2 i : ℤ)) ≤
          (∑ i : Fin N2, y2 i) * ((∑ i : Fin N2, y2 i) + 1) * ((∑ i : Fin N2, y2 i) + 2) := by
        refine ih N2 hN2_lt (by omega) c2 t2 x2 y2
          (fun i => by dsimp only [x2]; split_ifs; exact hx _; omega)
          (fun i => by dsimp only [y2]; split_ifs; exact hy _; omega)
          (fun i => htc ⟨m.val + i.val, by omega⟩)
          (fun i j hij => htdist _ _ (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))))
          ?_ ?_ ⟨⟨0, by omega⟩, by simpa [c2] using hcm⟩
        · intro i
          rw [path_degree_eq (by omega) i, path_neighbor_sum (by omega) (fun u => (c2 u : ℤ)) i]
          by_cases hi0 : 0 < i.val
          · have hlap_i := hlap ⟨m.val + i.val, by omega⟩
            rw [path_degree_eq hN2 ⟨m.val + i.val, by omega⟩,
              path_neighbor_sum hN2 (fun u => (c u : ℤ)) ⟨m.val + i.val, by omega⟩] at hlap_i
            simp only [y2, x2, c2, if_pos hi0] at hlap_i ⊢
            have h1' : (i.val = 0 ∨ i.val + 1 = N2) ↔ (m.val + i.val = 0 ∨ m.val + i.val + 1 = N) := by omega
            simp only [h1']
            rw [dif_pos (by omega : 0 < i.val)]
            rw [dif_pos (by omega : 0 < m.val + i.val)] at hlap_i
            have hsub : (⟨m.val + (i.val - 1), by omega⟩ : Fin N) = ⟨m.val + i.val - 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hsub]
            by_cases hlt : i.val + 1 < N2
            · rw [dif_pos hlt]
              rw [dif_pos (by omega : m.val + i.val + 1 < N)] at hlap_i
              have hadd : (⟨m.val + (i.val + 1), by omega⟩ : Fin N) = ⟨m.val + i.val + 1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hadd]
              exact hlap_i
            · rw [dif_neg hlt]
              rw [dif_neg (by omega : ¬ m.val + i.val + 1 < N)] at hlap_i
              exact hlap_i
          · have hi_eq : i.val = 0 := by omega
            simp only [y2, x2, if_neg hi0]
            have hci : c2 i = 0 := by
              have : (⟨m.val + i.val, by omega⟩ : Fin N) = m := Fin.ext (by dsimp only; omega)
              simpa [c2, this] using hcm
            rw [hci, Nat.cast_zero, mul_zero, sub_zero, zero_add,
              dif_neg (by omega : ¬ 0 < i.val), zero_add, dif_pos (by omega : i.val + 1 < N2)]
            simp only [c2, hi_eq, zero_add]
        · intro i
          by_cases hi0 : 0 < i.val
          · simp only [y2, if_pos hi0]
            have hb := hbound ⟨m.val + i.val, by omega⟩
            refine le_trans ?_ hb
            have hle : (((SimpleGraph.pathGraph N2).neighborFinset i).filter (fun u => t2 i < t2 u)).card ≤
                (((SimpleGraph.pathGraph N).neighborFinset ⟨m.val + i.val, by omega⟩).filter
                  (fun u => t ⟨m.val + i.val, by omega⟩ < t u)).card := by
              refine Finset.card_le_card_of_injOn (fun u => ⟨m.val + u.val, by omega⟩) ?_ ?_
              · intro u hu
                simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
                  SimpleGraph.pathGraph_adj] at hu ⊢
                exact ⟨by omega, hu.2⟩
              · intro a _ b _ hab
                have hv := congrArg Fin.val hab; dsimp only at hv; exact Fin.ext (by omega)
            exact_mod_cast hle
          · have hi_eq : i.val = 0 := by omega
            simp only [y2, if_neg hi0]
            have hnf : (SimpleGraph.pathGraph N2).neighborFinset i = {⟨1, by omega⟩} := by
              ext u; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
                Finset.mem_singleton, Fin.ext_iff]; omega
            rw [hnf]
            by_cases hcnext : c ⟨m.val + 1, by omega⟩ = 0
            · have htnext : t ⟨m.val + 1, by omega⟩ = 0 := (htc _).mpr hcnext
              have htm : t2 i = 0 := (htc ⟨m.val + i.val, by omega⟩).mpr (by
                have : (⟨m.val + i.val, by omega⟩ : Fin N) = m := Fin.ext (by dsimp only; omega)
                rwa [this])
              have hfilt : ({⟨1, by omega⟩} : Finset (Fin N2)).filter (fun u => t2 i < t2 u) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro u hu; rw [Finset.mem_singleton] at hu; subst hu
                simp [t2, htnext, htm]
              rw [hfilt]; simp
            · have hcard : (({⟨1, by omega⟩} : Finset (Fin N2)).filter
                  (fun u => t2 i < t2 u)).card ≤ 1 :=
                le_trans (Finset.card_filter_le _ _) (by simp)
              omega
      have hsplit : ∀ f : Fin N → ℤ,
          (∑ i : Fin N, f i) =
          (∑ j ∈ Finset.range m.val, if h : j < N then f ⟨j, h⟩ else 0) +
          f m +
          (∑ j ∈ Finset.range (N - m.val - 1), if h : m.val + 1 + j < N then f ⟨m.val + 1 + j, h⟩ else 0) := by
        intro f
        rw [fin_sum_eq_range]
        have hrange : Finset.range N = Finset.range (m.val + 1 + (N - m.val - 1)) := by
          congr 1; omega
        rw [hrange, Finset.sum_range_add, Finset.sum_range_succ, dif_pos m.isLt]
      have hc_sum : (∑ i : Fin N, (c i : ℤ)) =
          (∑ i : Fin N1, (c1 i : ℤ)) + (∑ i : Fin N2, (c2 i : ℤ)) := by
        have hc_all := hsplit (fun i => (c i : ℤ))
        have hc1_eq : (∑ i : Fin N1, (c1 i : ℤ)) =
            ∑ j ∈ Finset.range m.val, if h : j < N then (c ⟨j, h⟩ : ℤ) else 0 := by
          rw [fin_sum_eq_range]
          have hr1 : Finset.range N1 = Finset.range (m.val + 1) := rfl
          rw [hr1, Finset.sum_range_succ, dif_pos (by omega)]
          have hcm' : (c1 ⟨m.val, by omega⟩ : ℤ) = 0 := by simpa [c1] using hcm
          rw [hcm', add_zero]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [dif_pos (by omega : j < N1), dif_pos (by omega : j < N)]
        have hc2_eq : (∑ i : Fin N2, (c2 i : ℤ)) =
            ∑ j ∈ Finset.range (N - m.val - 1), if h : m.val + 1 + j < N then (c ⟨m.val + 1 + j, h⟩ : ℤ) else 0 := by
          rw [fin_sum_eq_range]
          have hr2 : Finset.range N2 = Finset.range ((N - m.val - 1) + 1) := by congr 1; omega
          rw [hr2, Finset.sum_range_succ', dif_pos (by omega)]
          have hcm' : (c2 ⟨0, by omega⟩ : ℤ) = 0 := by simpa [c2] using hcm
          rw [hcm', add_zero]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [dif_pos (by omega), dif_pos (by omega)]
          simp only [c2]
          congr 2; apply Fin.ext; dsimp only; omega
        rw [hc_all, hc1_eq, hc2_eq, hcm, Nat.cast_zero, add_zero]
      have hy_sum : (∑ i : Fin N1, y1 i) + (∑ i : Fin N2, y2 i) ≤ ∑ i : Fin N, y i := by
        have hlap_m := hlap m
        rw [hcm, Nat.cast_zero, mul_zero, sub_zero,
          path_neighbor_sum hN2 (fun u => (c u : ℤ)) m, dif_pos hm0, dif_pos hmN] at hlap_m
        have hxm : 0 ≤ x m := hx m
        have hym_ge : (c ⟨m.val - 1, by omega⟩ : ℤ) + (c ⟨m.val + 1, by omega⟩ : ℤ) ≤ y m := by
          linarith
        have hy1_eq : (∑ i : Fin N1, y1 i) =
            (∑ j ∈ Finset.range m.val, if h : j < N then y ⟨j, h⟩ else 0) +
              (c ⟨m.val - 1, by omega⟩ : ℤ) := by
          rw [fin_sum_eq_range]
          have hr1 : Finset.range N1 = Finset.range (m.val + 1) := rfl
          rw [hr1, Finset.sum_range_succ, dif_pos (by omega)]
          simp only [y1, lt_irrefl, ↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [dif_pos (by omega), dif_pos (by omega), if_pos hj]
        have hy2_eq : (∑ i : Fin N2, y2 i) =
            (∑ j ∈ Finset.range (N - m.val - 1), if h : m.val + 1 + j < N then y ⟨m.val + 1 + j, h⟩ else 0) +
              (c ⟨m.val + 1, by omega⟩ : ℤ) := by
          rw [fin_sum_eq_range]
          have hr2 : Finset.range N2 = Finset.range ((N - m.val - 1) + 1) := by congr 1; omega
          rw [hr2, Finset.sum_range_succ', dif_pos (by omega)]
          simp only [y2, lt_irrefl, ↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [dif_pos (by omega), dif_pos (by omega), if_pos (by omega : 0 < j + 1)]
          congr 1; apply Fin.ext; dsimp only; omega
        rw [hsplit y, hy1_eq, hy2_eq]
        linarith
      have hK1_nn : 0 ≤ ∑ i : Fin N1, y1 i := Finset.sum_nonneg fun i _ => by
        dsimp only [y1]; split_ifs; exact hy _; omega
      have hK2_nn : 0 ≤ ∑ i : Fin N2, y2 i := Finset.sum_nonneg fun i _ => by
        dsimp only [y2]; split_ifs; exact hy _; omega
      have hsup : ∀ a b K : ℤ, 0 ≤ a → 0 ≤ b → a + b ≤ K →
          a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) ≤ K * (K + 1) * (K + 2) := by
        intro a b K ha hb hab
        have h1' : a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) ≤
            (a + b) * (a + b + 1) * (a + b + 2) := by
          have : (a + b) * (a + b + 1) * (a + b + 2) -
              (a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2)) =
              3 * a * b * (a + b + 2) := by ring
          have hnn : 0 ≤ 3 * a * b * (a + b + 2) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hb) (by linarith)
          linarith
        have h2' : (a + b) * (a + b + 1) * (a + b + 2) ≤ K * (K + 1) * (K + 2) := by
          have hK0 : 0 ≤ K := by linarith
          have h1'' : (a + b) * (a + b + 1) ≤ K * (K + 1) :=
            mul_le_mul hab (by linarith) (by linarith) hK0
          exact mul_le_mul h1'' (by linarith) (by linarith) (mul_nonneg hK0 (by linarith))
        linarith
      have hcomb := hsup _ _ _ hK1_nn hK2_nn hy_sum
      rw [hc_sum]
      linarith
    · push Not at hint
      have hint_pos : ∀ i : Fin N, 0 < i.val → i.val + 1 < N → 0 < c i := fun i h1 h2 =>
        Nat.pos_of_ne_zero (hint i h1 h2)
      by_cases h0 : c ⟨0, by omega⟩ = 0
      · by_cases hlast : c ⟨N - 1, by omega⟩ = 0
        · by_cases hN2' : N = 2
          · subst hN2'
            have hc0 : ∀ i : Fin 2, c i = 0 := fun i => by
              fin_cases i
              · exact h0
              · exact hlast
            simp only [hc0, Nat.cast_zero, Finset.sum_const_zero, mul_zero]
            have hK_nn : 0 ≤ ∑ i : Fin 2, y i := Finset.sum_nonneg fun i _ => hy i
            exact mul_nonneg (mul_nonneg hK_nn (by linarith)) (by linarith)
          · have hN3 : 3 ≤ N := by omega
            set K : ℤ := ∑ i : Fin N, y i
            have hsum_xy : ∑ i : Fin N, x i = K := by
              have h0lap := path_laplacian_pair c (fun _ => (1 : ℤ))
              have hrhs : (∑ i : Fin N, (c i : ℤ) *
                  (((SimpleGraph.pathGraph N).degree i : ℤ) * 1 -
                    ∑ _u ∈ (SimpleGraph.pathGraph N).neighborFinset i, (1 : ℤ))) = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_
                simp [SimpleGraph.card_neighborFinset_eq_degree]
              rw [hrhs] at h0lap
              have hdiff : ∑ i : Fin N, (y i - x i) = 0 := by
                have : ∀ i : Fin N, y i - x i =
                    -(1 * (((SimpleGraph.pathGraph N).degree i : ℤ) * (c i : ℤ) -
                      ∑ u ∈ (SimpleGraph.pathGraph N).neighborFinset i, (c u : ℤ))) := by
                  intro i; rw [hlap i]; ring
                simp_rw [this, Finset.sum_neg_distrib, h0lap, neg_zero]
              rw [Finset.sum_sub_distrib] at hdiff
              linarith
            have hL_le_K : ((N - 1 : ℕ) : ℤ) ≤ K := by
              have hact : (∑ j ∈ Finset.range (N - 1),
                  if h : j + 1 < N then
                    if 0 < c ⟨j, by omega⟩ ∨ 0 < c ⟨j + 1, h⟩ then (1 : ℤ) else 0
                  else 0) ≤ K := by
                rw [← path_sum_active_edges_eq c t htc htdist]
                exact Finset.sum_le_sum fun i _ => hbound i
              have hall : ∀ j ∈ Finset.range (N - 1),
                  (if h : j + 1 < N then
                    if 0 < c ⟨j, by omega⟩ ∨ 0 < c ⟨j + 1, h⟩ then (1 : ℤ) else 0
                  else 0) = 1 := by
                intro j hj
                rw [Finset.mem_range] at hj
                rw [dif_pos (by omega : j + 1 < N)]
                by_cases hj0 : j = 0
                · rw [if_pos (Or.inr (hint_pos ⟨j + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)))]
                · rw [if_pos (Or.inl (hint_pos ⟨j, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)))]
              rw [Finset.sum_congr rfl hall] at hact
              simpa using hact
            let w : Fin N → ℤ := fun i => (i.val : ℤ) * ((N - 1 : ℤ) - (i.val : ℤ))
            have hw_nn : ∀ i : Fin N, 0 ≤ w i := fun i => by
              dsimp only [w]
              have h1 : (0 : ℤ) ≤ i.val := Nat.cast_nonneg _
              have h2 : (i.val : ℤ) ≤ N - 1 := by omega
              nlinarith
            have hw_ub : ∀ i : Fin N, 4 * w i ≤ ((N - 1 : ℕ) : ℤ) ^ 2 := fun i => by
              dsimp only [w]
              have : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
              rw [this]
              nlinarith [sq_nonneg (2 * (i.val : ℤ) - ((N : ℤ) - 1))]
            have hpot : 2 * (∑ i : Fin N, (c i : ℤ)) = ∑ i : Fin N, w i * (x i - y i) := by
              have hdiff : ∀ i : Fin N, w i * (x i - y i) =
                  w i * (((SimpleGraph.pathGraph N).degree i : ℤ) * (c i : ℤ) -
                    ∑ u ∈ (SimpleGraph.pathGraph N).neighborFinset i, (c u : ℤ)) := by
                intro i; rw [hlap i]; ring
              simp_rw [hdiff, path_laplacian_pair]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi0' : i.val = 0
              · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0'
                rw [hi, h0]; simp
              · by_cases hilast' : i.val + 1 = N
                · have hi : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hi, hlast]; simp
                · rw [path_degree_eq hN2 i, if_neg (by tauto), path_neighbor_sum hN2 w i,
                    dif_pos (by omega), dif_pos (by omega)]
                  simp only [w]
                  have hsub : ((i.val - 1 : ℕ) : ℤ) = (i.val : ℤ) - 1 := by omega
                  push_cast
                  rw [hsub]
                  ring
            have h8c : 8 * (∑ i : Fin N, (c i : ℤ)) ≤ ((N - 1 : ℕ) : ℤ) ^ 2 * K := by
              calc 8 * (∑ i : Fin N, (c i : ℤ))
                  = ∑ i : Fin N, (4 * w i) * (x i - y i) := by
                    rw [show (8 : ℤ) = 4 * 2 by norm_num, mul_assoc, hpot, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ => by ring
                _ ≤ ∑ i : Fin N, (4 * w i) * x i :=
                    Finset.sum_le_sum fun i _ => by nlinarith [hw_nn i, hy i]
                _ ≤ ∑ i : Fin N, ((N - 1 : ℕ) : ℤ) ^ 2 * x i :=
                    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw_ub i) (hx i)
                _ = ((N - 1 : ℕ) : ℤ) ^ 2 * K := by rw [← Finset.mul_sum, hsum_xy]
            have hK_nn : 0 ≤ K := Finset.sum_nonneg fun i _ => hy i
            have hL_nn : (0 : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := Nat.cast_nonneg _
            have hsq : ((N - 1 : ℕ) : ℤ) ^ 2 ≤ K ^ 2 := by nlinarith
            have hcube : ((N - 1 : ℕ) : ℤ) ^ 2 * K ≤ K * (K + 1) * (K + 2) := by
              have h1' : ((N - 1 : ℕ) : ℤ) ^ 2 * K ≤ K ^ 2 * K :=
                mul_le_mul_of_nonneg_right hsq hK_nn
              have h2' : K ^ 2 * K ≤ K * (K + 1) * (K + 2) := by
                have : K * (K + 1) * (K + 2) - K ^ 2 * K = 3 * K ^ 2 + 2 * K := by ring
                nlinarith
              linarith
            have hc_nn : 0 ≤ ∑ i : Fin N, (c i : ℤ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
            linarith
        · let cr : Fin N → ℕ := fun i => c i.rev
          let tr : Fin N → ℕ := fun i => t i.rev
          let xr : Fin N → ℤ := fun i => x i.rev
          let yr : Fin N → ℤ := fun i => y i.rev
          have hadj_rev : ∀ i u : Fin N,
              (SimpleGraph.pathGraph N).Adj i.rev u.rev ↔ (SimpleGraph.pathGraph N).Adj i u := by
            intro i u
            simp only [SimpleGraph.pathGraph_adj, Fin.val_rev]
            omega
          have hdeg_rev : ∀ i : Fin N,
              (SimpleGraph.pathGraph N).degree i.rev = (SimpleGraph.pathGraph N).degree i := by
            intro i
            rw [path_degree_eq hN2 i.rev, path_degree_eq hN2 i, Fin.val_rev]
            have : (N - (i.val + 1) = 0 ∨ N - (i.val + 1) + 1 = N) ↔
                (i.val = 0 ∨ i.val + 1 = N) := by omega
            simp [this]
          have hnb_rev : ∀ i : Fin N,
              ∑ u ∈ (SimpleGraph.pathGraph N).neighborFinset i, (cr u : ℤ) =
              ∑ u ∈ (SimpleGraph.pathGraph N).neighborFinset i.rev, (c u : ℤ) := by
            intro i
            refine Finset.sum_nbij (fun u => u.rev) ?_ ?_ ?_ ?_
            · intro u hu
              rw [SimpleGraph.mem_neighborFinset] at hu ⊢
              exact (hadj_rev i u).mpr hu
            · intro a _ b _ hab; exact Fin.rev_injective hab
            · intro u hu
              refine ⟨u.rev, ?_, Fin.rev_rev u⟩
              simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu ⊢
              rwa [← hadj_rev, Fin.rev_rev]
            · intro _ _; rfl
          have hcard_rev : ∀ i : Fin N,
              (((SimpleGraph.pathGraph N).neighborFinset i).filter (fun u => tr i < tr u)).card =
              (((SimpleGraph.pathGraph N).neighborFinset i.rev).filter (fun u => t i.rev < t u)).card := by
            intro i
            refine Finset.card_bij (fun u _ => u.rev) ?_ ?_ ?_
            · intro u hu
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu ⊢
              exact ⟨(hadj_rev i u).mpr hu.1, hu.2⟩
            · intro a _ b _ hab; exact Fin.rev_injective hab
            · intro u hu
              refine ⟨u.rev, ?_, Fin.rev_rev u⟩
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu ⊢
              refine ⟨?_, by simpa [tr] using hu.2⟩
              have h1 := hu.1
              rwa [← hadj_rev, Fin.rev_rev]
          have hbd := path_right_zero_bound hN2 cr tr xr yr
            (fun i => hx i.rev) (fun i => hy i.rev) (fun i => htc i.rev)
            (fun i j hij => htdist _ _ (fun h => hij (Fin.rev_injective h)))
            (fun i => by dsimp only [yr, xr, cr]; rw [hnb_rev i, ← hdeg_rev i]; exact hlap i.rev)
            (fun i => by rw [hcard_rev i]; exact hbound i.rev)
            (by
              have hrev : (⟨N - 1, by omega⟩ : Fin N).rev = ⟨0, by omega⟩ := by
                apply Fin.ext; simp only [Fin.val_rev]; omega
              simpa [cr, hrev] using h0)
            (fun i hi => by
              by_cases hi0' : i.val = 0
              · have hrev : i.rev = ⟨N - 1, by omega⟩ := by
                  apply Fin.ext; simp only [Fin.val_rev, hi0']
                have : c i.rev ≠ 0 := by rwa [hrev]
                exact Nat.pos_of_ne_zero this
              · exact hint_pos i.rev (by simp only [Fin.val_rev]; omega) (by simp only [Fin.val_rev]; omega))
          have hsum_c : (∑ i : Fin N, (cr i : ℤ)) = ∑ i : Fin N, (c i : ℤ) :=
            Equiv.sum_comp Fin.revPerm (fun i => (c i : ℤ))
          have hsum_y : (∑ i : Fin N, yr i) = ∑ i : Fin N, y i :=
            Equiv.sum_comp Fin.revPerm y
          rwa [hsum_c, hsum_y] at hbd
      · have hlast : c ⟨N - 1, by omega⟩ = 0 := by
          by_cases h1 : i₀.val = 0
          · have hi0_eq : i₀ = ⟨0, by omega⟩ := Fin.ext h1
            exact absurd (hi0_eq ▸ hi₀) h0
          · by_cases h2 : i₀.val + 1 = N
            · have hi0_eq : i₀ = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              exact hi0_eq ▸ hi₀
            · exact absurd hi₀ (hint i₀ (by omega) (by omega))
        refine path_right_zero_bound hN2 c t x y hx hy htc htdist hlap hbound hlast ?_
        intro i hi
        by_cases hi0' : i.val = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext hi0'
          rw [this]; exact Nat.pos_of_ne_zero h0
        · exact hint_pos i (by omega) hi

theorem OMA.solution : type_of% @OMA.S_mo_178545.main := by
  intro k
  let P := SimpleGraph.pathGraph (k + 2)
  let S := SimpleGraph.starGraph (0 : Fin (k + 2))
  refine ⟨criticalOrder_eq_one_of_isTree (isTree_pathGraph_succ (k + 1)),
    criticalOrder_eq_one_of_isTree (SimpleGraph.isTree_starGraph _), ?_, star_greatest k⟩
  constructor
  · refine ⟨fun i => if i.val = 0 then (k : ℤ) else 0,
      fun i => if 1 ≤ i.val ∧ i.val ≤ k then 1 else 0,
      fun i => by dsimp only; split_ifs <;> omega, ?_, path_lower_aux (k + 2) (by omega) k le_rfl⟩
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (k + 2))]
    · simp
    · intro i _ hi
      have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro l ⟨x, y, hx, hsum, hplay⟩
    obtain ⟨hy, hysum, c, t, hcsum, htc, htdist, hlap, hbound⟩ := plays_firing_data hplay hx
    have hK : ∑ i : Fin (k + 2), y i = (k : ℤ) := hysum.trans hsum
    have hex0 : ∃ i₀ : Fin (k + 2), c i₀ = 0 := by
      by_contra hall
      push Not at hall
      have hact : (∑ j ∈ Finset.range (k + 2 - 1),
          if h : j + 1 < k + 2 then
            if 0 < c ⟨j, by omega⟩ ∨ 0 < c ⟨j + 1, h⟩ then (1 : ℤ) else 0
          else 0) ≤ k := by
        rw [← path_sum_active_edges_eq c t htc htdist, ← hK]
        exact Finset.sum_le_sum fun i _ => hbound i
      have hall1 : ∀ j ∈ Finset.range (k + 2 - 1),
          (if h : j + 1 < k + 2 then
            if 0 < c ⟨j, by omega⟩ ∨ 0 < c ⟨j + 1, h⟩ then (1 : ℤ) else 0
          else 0) = 1 := by
        intro j hj; rw [Finset.mem_range] at hj
        rw [dif_pos (by omega), if_pos (Or.inl (Nat.pos_of_ne_zero (hall ⟨j, by omega⟩)))]
      rw [Finset.sum_congr rfl hall1] at hact
      simp at hact
    have hbd := path_firing_bound (k + 2) (by omega) c t x y hx hy htc htdist hlap hbound hex0
    rw [hK] at hbd
    have hcsum_z : ∑ i : Fin (k + 2), (c i : ℤ) = (l : ℤ) := by
      rw [← Nat.cast_sum, hcsum]
    rw [hcsum_z] at hbd
    have hcho : (6 : ℤ) * ((k + 2).choose 3 : ℤ) = (k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 2) := by
      exact_mod_cast six_mul_choose_three k
    omega
