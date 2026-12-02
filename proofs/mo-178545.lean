import OMAStatements.S_mo_178545

open Finset OMA.S_mo_178545
open scoped Classical

private lemma criticalOrder_eq_one_of_isTree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsTree) : criticalOrder G = 1 := by
  have : Unique {T : SimpleGraph V // T ≤ G ∧ T.IsTree} :=
    { default := ⟨G, le_rfl, hG⟩
      uniq := fun ⟨T, hle, hT⟩ => by
        apply Subtype.ext
        have hsub : T.edgeFinset ⊆ G.edgeFinset := by
          intro e he
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact SimpleGraph.edgeSet_mono hle he
        have hcardT : T.edgeFinset.card + 1 = Fintype.card V := by
          have h := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
          simpa [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset] using h
        have hcardG : G.edgeFinset.card + 1 = Fintype.card V := by
          have h := (SimpleGraph.isTree_iff_connected_and_card.mp hG).2
          simpa [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset] using h
        have heq : T.edgeFinset = G.edgeFinset :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        exact SimpleGraph.edgeFinset_inj.mp heq }
  exact Nat.card_unique

private lemma pathGraph_neighborFinset {n : ℕ} (hn : 2 ≤ n) (u : Fin n)
    {inst : Fintype ((SimpleGraph.pathGraph n).neighborSet u)} :
    @SimpleGraph.neighborFinset _ (SimpleGraph.pathGraph n) u inst =
      if h0 : u.1 = 0 then {⟨1, by omega⟩}
      else if h1 : u.1 = n - 1 then {⟨n - 2, by omega⟩}
      else {⟨u.1 - 1, by omega⟩, ⟨u.1 + 1, by omega⟩} := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
  split_ifs with h0 h1
  · simp only [Finset.mem_singleton, Fin.ext_iff]
    omega
  · simp only [Finset.mem_singleton, Fin.ext_iff]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega

private lemma pathGraph_degree {n : ℕ} (hn : 2 ≤ n) (u : Fin n)
    {inst : Fintype ((SimpleGraph.pathGraph n).neighborSet u)} :
    @SimpleGraph.degree _ (SimpleGraph.pathGraph n) u inst =
      if u.1 = 0 ∨ u.1 = n - 1 then 1 else 2 := by
  rw [SimpleGraph.degree, pathGraph_neighborFinset hn u]
  split_ifs with h0 h1 h2 h3
  · simp
  · omega
  · simp
  · omega
  · omega
  · rw [Finset.card_pair]
    intro heq
    have := congrArg Fin.val heq
    dsimp at this
    omega

private lemma pathGraph_isTree (k : ℕ) : (SimpleGraph.pathGraph (k + 2)).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hconn : (SimpleGraph.pathGraph (k + 2)).Connected := by
    have hreach : ∀ m (hm : m < k + 2),
        (SimpleGraph.pathGraph (k + 2)).Reachable ⟨0, by omega⟩ ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro hm
        have hadj : (SimpleGraph.pathGraph (k + 2)).Adj ⟨m, by omega⟩ ⟨m + 1, hm⟩ := by
          rw [SimpleGraph.pathGraph_adj]
          exact Or.inl rfl
        exact (ih (by omega)).trans hadj.reachable
    refine ⟨fun u v => (hreach u.1 u.2).symm.trans (hreach v.1 v.2)⟩
  refine ⟨hconn, ?_⟩
  have hsum : ∑ v : Fin (k + 2), (SimpleGraph.pathGraph (k + 2)).degree v = 2 * (k + 1) := by
    have hdeg : ∀ v : Fin (k + 2), (SimpleGraph.pathGraph (k + 2)).degree v =
        2 - (if v.1 = 0 then 1 else 0) - (if v.1 = k + 1 then 1 else 0) := by
      intro v
      rw [pathGraph_degree (by omega)]
      split_ifs <;> omega
    have hsum_z : (∑ v : Fin (k + 2), ((SimpleGraph.pathGraph (k + 2)).degree v : ℤ)) =
        2 * (k + 1 : ℤ) := by
      have : ∀ v : Fin (k + 2), ((SimpleGraph.pathGraph (k + 2)).degree v : ℤ) =
          2 - (if v = ⟨0, by omega⟩ then 1 else 0) - (if v = ⟨k + 1, by omega⟩ then 1 else 0) := by
        intro v
        rw [pathGraph_degree (by omega)]
        simp only [Fin.ext_iff]
        split_ifs <;> omega
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp
      ring
    exact_mod_cast hsum_z
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (SimpleGraph.pathGraph (k + 2))
  have hcard : (SimpleGraph.pathGraph (k + 2)).edgeFinset.card = k + 1 := by omega
  simpa [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset] using hcard

private lemma starGraph_neighborFinset (k : ℕ) (u : Fin (k + 2))
    {inst : Fintype ((SimpleGraph.starGraph (0 : Fin (k + 2))).neighborSet u)} :
    @SimpleGraph.neighborFinset _ (SimpleGraph.starGraph (0 : Fin (k + 2))) u inst =
      if u = 0 then Finset.univ.erase 0 else {0} := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj]
  split_ifs with hu
  · subst hu
    simp [ne_comm]
  · simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl | rfl⟩
      · exact absurd rfl hu
      · rfl
    · rintro rfl
      exact ⟨hu, Or.inr rfl⟩

private lemma starGraph_degree (k : ℕ) (u : Fin (k + 2))
    {inst : Fintype ((SimpleGraph.starGraph (0 : Fin (k + 2))).neighborSet u)} :
    @SimpleGraph.degree _ (SimpleGraph.starGraph (0 : Fin (k + 2))) u inst =
      if u = 0 then k + 1 else 1 := by
  rw [SimpleGraph.degree, starGraph_neighborFinset k u]
  split_ifs
  · simp
  · simp

private lemma starGraph_isTree (k : ℕ) : (SimpleGraph.starGraph (0 : Fin (k + 2))).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hconn : (SimpleGraph.starGraph (0 : Fin (k + 2))).Connected := by
    have hreach : ∀ v : Fin (k + 2), (SimpleGraph.starGraph (0 : Fin (k + 2))).Reachable 0 v := by
      intro v
      by_cases hv : v = 0
      · subst hv; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.starGraph_adj, Ne.symm hv])
    exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
  refine ⟨hconn, ?_⟩
  have hsum : ∑ v : Fin (k + 2), (SimpleGraph.starGraph (0 : Fin (k + 2))).degree v =
      2 * (k + 1) := by
    have hdeg : ∀ v : Fin (k + 2), ((SimpleGraph.starGraph (0 : Fin (k + 2))).degree v : ℤ) =
        1 + (if v = 0 then (k : ℤ) else 0) := by
      intro v
      rw [starGraph_degree k v]
      split_ifs <;> omega
    have hsum_z : (∑ v : Fin (k + 2), ((SimpleGraph.starGraph (0 : Fin (k + 2))).degree v : ℤ)) =
        2 * (k + 1 : ℤ) := by
      simp_rw [hdeg, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
      ring
    exact_mod_cast hsum_z
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (SimpleGraph.starGraph (0 : Fin (k + 2)))
  have hcard : (SimpleGraph.starGraph (0 : Fin (k + 2))).edgeFinset.card = k + 1 := by omega
  simpa [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset] using hcard

private lemma sum_fire {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V → ℤ) (v : V) :
    ∑ u, fire G x v u = ∑ u, x u := by
  unfold fire
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have hdeg : (∑ u : V, if G.Adj v u then (1 : ℤ) else 0) = (G.degree v : ℤ) := by
    rw [Finset.sum_boole, SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    exact_mod_cast congrArg Finset.card (by ext u; simp)
  rw [hdeg]
  ring

private lemma fire_nonneg {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x : V → ℤ} {v : V}
    (hx : ∀ u, 0 ≤ x u) (hleg : (G.degree v : ℤ) ≤ x v) :
    ∀ u, 0 ≤ fire G x v u := by
  intro u
  unfold fire
  split_ifs with h1 h2
  · subst h1; linarith
  · subst h1; linarith
  · linarith [hx u]
  · linarith [hx u]

private lemma plays_append {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y z : V → ℤ} {l₁ l₂ : ℕ}
    (h1 : Plays G x l₁ y) (h2 : Plays G y l₂ z) : Plays G x (l₁ + l₂) z := by
  induction h1 with
  | nil _ => simpa using h2
  | cons v hleg _ ih =>
    rw [Nat.add_right_comm]
    exact Plays.cons v hleg (ih h2)

private lemma plays_add_nonneg {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y z : V → ℤ} {l : ℕ}
    (h : Plays G x l y) (hz : ∀ u, 0 ≤ z u) : Plays G (x + z) l (y + z) := by
  induction h with
  | nil _ => exact Plays.nil _
  | @cons x' y' l' v hleg _ ih =>
    have hleg' : (G.degree v : ℤ) ≤ (x' + z) v := by
      change (G.degree v : ℤ) ≤ x' v + z v
      linarith [hz v]
    have hfire : fire G (x' + z) v = fire G x' v + z := by
      funext u
      simp only [fire, Pi.add_apply]
      ring
    exact Plays.cons v hleg' (hfire ▸ ih)

private inductive PlaysR {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (x : V → ℤ) : ℕ → (V → ℤ) → Prop
  | nil : PlaysR G x 0 x
  | snoc {y l} (v : V) (prev : PlaysR G x l y) (legal : (G.degree v : ℤ) ≤ y v) :
      PlaysR G x (l + 1) (fire G y v)

private lemma playsR_cons {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V → ℤ} {l : ℕ} (v : V) (hleg : (G.degree v : ℤ) ≤ x v)
    (h : PlaysR G (fire G x v) l y) : PlaysR G x (l + 1) y := by
  induction h with
  | nil => exact PlaysR.snoc v PlaysR.nil hleg
  | snoc w _ hw ih => exact PlaysR.snoc w ih hw

private lemma plays_to_playsR {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V → ℤ} {l : ℕ} (h : Plays G x l y) : PlaysR G x l y := by
  induction h with
  | nil _ => exact PlaysR.nil
  | cons v hleg _ ih => exact playsR_cons v hleg ih

private lemma exists_firing_data {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V → ℤ} {l : ℕ} (hx : ∀ u, 0 ≤ x u) (h : Plays G x l y) :
    ∃ (f T : V → ℕ),
      (∑ u, f u) = l ∧
      (∀ u, 0 ≤ y u) ∧
      (∑ u, y u) = (∑ u, x u) ∧
      (∀ u, y u = x u - (G.degree u : ℤ) * (f u : ℤ) +
        ∑ v ∈ G.neighborFinset u, (f v : ℤ)) ∧
      (∀ u, 0 < f u → T u < l) ∧
      (∀ u v, G.Adj u v → 0 < f u → 0 < f v → T u ≠ T v) ∧
      (∀ u, ((Finset.univ.filter fun v => G.Adj u v ∧ 0 < f v ∧
        (f u = 0 ∨ T u < T v)).card : ℤ) ≤ y u) := by
  have hR := plays_to_playsR h
  clear h
  induction hR with
  | nil =>
    refine ⟨0, 0, by simp, hx, rfl, fun u => by simp, fun u h => by simp at h,
      fun u v _ hu => by simp at hu, fun u => ?_⟩
    have : (Finset.univ.filter fun v : V => G.Adj u v ∧ 0 < (0 : V → ℕ) v ∧
        ((0 : V → ℕ) u = 0 ∨ (0 : V → ℕ) u < (0 : V → ℕ) v)) = ∅ := by
      ext v; simp
    rw [this]; simpa using hx u
  | @snoc y l w prev hleg ih =>
    obtain ⟨f, T, hsumf, hy_nn, hsumy, hlap, hT_lt, hT_ne, hedge⟩ := ih
    let f' : V → ℕ := fun u => if u = w then f w + 1 else f u
    let T' : V → ℕ := fun u => if u = w then l else T u
    refine ⟨f', T', ?_, fire_nonneg hy_nn hleg, (sum_fire G y w).trans hsumy, ?_, ?_, ?_, ?_⟩
    · have : ∑ u : V, f' u = (∑ u : V, f u) + 1 := by
        have hdiff : ∀ u : V, f' u = f u + (if u = w then 1 else 0) := by
          intro u; dsimp only [f']; split_ifs with huw
          · subst huw; omega
          · omega
        simp_rw [hdiff, Finset.sum_add_distrib]
        simp
      omega
    · intro u
      unfold fire
      rw [hlap u]
      have hsum_nb : (∑ v ∈ G.neighborFinset u, (f' v : ℤ)) =
          (∑ v ∈ G.neighborFinset u, (f v : ℤ)) + (if G.Adj w u then 1 else 0) := by
        have hdiff : ∀ v : V, (f' v : ℤ) = (f v : ℤ) + (if v = w then 1 else 0) := by
          intro v; dsimp only [f']
          split_ifs with hvw
          · subst hvw; push_cast; ring
          · ring
        simp_rw [hdiff, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_eq']
        simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
      rw [hsum_nb]
      dsimp only [f']
      by_cases huw : u = w
      · subst huw
        simp only [↓reduceIte, G.loopless.irrefl]
        push_cast
        ring
      · simp only [huw, ↓reduceIte]
        ring
    · intro u hu
      dsimp only [f', T'] at hu ⊢
      split_ifs at hu ⊢ with huw
      · omega
      · exact lt_trans (hT_lt u hu) (Nat.lt_succ_self l)
    · intro u v huv hu hv
      dsimp only [f', T'] at hu hv ⊢
      by_cases huw : u = w
      · subst huw
        have hvw : v ≠ u := huv.ne'
        simp only [↓reduceIte, hvw]
        have := hT_lt v (by simpa [hvw] using hv)
        omega
      · by_cases hvw : v = w
        · subst hvw
          simp only [huw, ↓reduceIte]
          have := hT_lt u (by simpa [huw] using hu)
          omega
        · simp only [huw, hvw, ↓reduceIte]
          exact hT_ne u v huv (by simpa [huw] using hu) (by simpa [hvw] using hv)
    · intro u
      by_cases huw : u = w
      · subst huw
        have hempty : (Finset.univ.filter fun v : V => G.Adj u v ∧ 0 < f' v ∧
            (f' u = 0 ∨ T' u < T' v)) = ∅ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro huv hv hor
          have hvu : v ≠ u := huv.ne'
          dsimp only [f', T'] at hv hor
          simp only [↓reduceIte, hvu] at hv hor
          rcases hor with h0 | hlt
          · omega
          · have := hT_lt v hv
            omega
        rw [hempty]
        simpa using fire_nonneg hy_nn hleg u
      · set S := Finset.univ.filter fun v : V => G.Adj u v ∧ 0 < f v ∧ (f u = 0 ∨ T u < T v)
        set S' := Finset.univ.filter fun v : V => G.Adj u v ∧ 0 < f' v ∧ (f' u = 0 ∨ T' u < T' v)
        by_cases hadj : G.Adj w u
        · have hsub : S' ⊆ insert w S := by
            intro v hv
            rw [Finset.mem_insert]
            by_cases hvw : v = w
            · exact Or.inl hvw
            · right
              simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, f', T',
                huw, hvw, ↓reduceIte] at hv ⊢
              exact hv
          have hcard : S'.card ≤ S.card + 1 :=
            le_trans (Finset.card_le_card hsub) (Finset.card_insert_le w S)
          have hfire_u : fire G y w u = y u + 1 := by
            simp [fire, huw, hadj]
          rw [hfire_u]
          have hS : (S.card : ℤ) ≤ y u := hedge u
          change (S'.card : ℤ) ≤ y u + 1
          omega
        · have hsub : S' ⊆ S := by
            intro v hv
            simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            have hvw : v ≠ w := fun h => hadj (h ▸ hv.1.symm)
            simpa [f', T', huw, hvw] using hv
          have hcard : S'.card ≤ S.card := Finset.card_le_card hsub
          have hfire_u : fire G y w u = y u := by
            simp [fire, huw, hadj]
          rw [hfire_u]
          have hS : (S.card : ℤ) ≤ y u := hedge u
          change (S'.card : ℤ) ≤ y u
          omega

private lemma sum_tri_eq_choose3 (n : ℕ) :
    ∑ s ∈ Finset.range n, ∑ r ∈ Finset.Ico s n, (n - r) = (n + 2).choose 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∀ s ∈ Finset.range n,
        ∑ r ∈ Finset.Ico s (n + 1), (n + 1 - r) =
          (∑ r ∈ Finset.Ico s n, (n - r)) + (n + 1 - s) := by
      intro s hs
      have hslt : s < n := Finset.mem_range.mp hs
      rw [Finset.sum_Ico_succ_top (le_of_lt hslt)]
      have hterm : ∑ r ∈ Finset.Ico s n, (n + 1 - r) =
          (∑ r ∈ Finset.Ico s n, (n - r)) + (n - s) := by
        have h1 : ∀ r ∈ Finset.Ico s n, n + 1 - r = (n - r) + 1 := by
          intro r hr; have := (Finset.mem_Ico.mp hr).2; omega
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        simp
      rw [hterm]
      omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih]
    have hlast : ∑ r ∈ Finset.Ico n (n + 1), (n + 1 - r) = 1 := by simp
    rw [hlast]
    have hlin : (∑ s ∈ Finset.range n, (n + 1 - s)) + 1 = (n + 2).choose 2 := by
      have h2 : ∀ m : ℕ, ∑ s ∈ Finset.range m, (m - s) = (m + 1).choose 2 := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ]
          have h1 : ∀ s ∈ Finset.range m, m + 1 - s = (m - s) + 1 := by
            intro s hs; have := Finset.mem_range.mp hs; omega
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ihm]
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
            Nat.add_sub_cancel_left]
          have hc := Nat.choose_succ_succ (m + 1) 1
          rw [Nat.choose_one_right] at hc
          change (m + 1 + 1).choose 2 = (m + 1) + (m + 1).choose 2 at hc
          omega
      have h3 := h2 (n + 1)
      rw [Finset.sum_range_succ] at h3
      simpa using h3
    rw [add_assoc, hlin, Nat.choose_succ_succ (n + 2) 2, add_comm]

private lemma choose3_superadd (a b : ℕ) :
    (a + 2).choose 3 + (b + 2).choose 3 ≤ (a + b + 2).choose 3 := by
  have hformula : ∀ m : ℕ, 6 * (m + 2).choose 3 = m * (m + 1) * (m + 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.choose_succ_succ, mul_add, ih]
      have h2 : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
        simpa [Nat.descFactorial_succ, mul_comm] using
          (Nat.descFactorial_eq_factorial_mul_choose (m + 2) 2).symm
      nlinarith
  have h1 := hformula a
  have h2 := hformula b
  have h3 := hformula (a + b)
  have h4 : a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) ≤ (a + b) * (a + b + 1) * (a + b + 2) := by
    have : (a + b) * (a + b + 1) * (a + b + 2) =
        a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + 3 * a * b * (a + b + 1) + 3 * a * b := by ring
    omega
  omega

private lemma path_lengths_mem (k : ℕ) : ((k + 2).choose 3) ∈ lengths (SimpleGraph.pathGraph (k + 2)) k := by
  set P := SimpleGraph.pathGraph (k + 2)
  let block : ℕ → ℕ → Fin (k + 2) → ℤ := fun a b u => if a ≤ u.1 ∧ u.1 < b then 1 else 0
  let e : ℕ → Fin (k + 2) → ℤ := fun j u => if u.1 = j then 1 else 0
  have hdeg0 : ∀ {inst : Fintype (P.neighborSet ⟨0, by omega⟩)},
      @SimpleGraph.degree _ P ⟨0, by omega⟩ inst = 1 := by
    intro inst
    change @SimpleGraph.degree _ (SimpleGraph.pathGraph (k + 2)) ⟨0, by omega⟩ inst = 1
    rw [@pathGraph_degree (k + 2) (by omega) ⟨0, by omega⟩ inst]
    simp
  have hdeg_mid : ∀ j (hj1 : 1 ≤ j) (hj2 : j ≤ k) {inst : Fintype (P.neighborSet ⟨j, by omega⟩)},
      @SimpleGraph.degree _ P ⟨j, by omega⟩ inst = 2 := by
    intro j hj1 hj2 inst
    change @SimpleGraph.degree _ (SimpleGraph.pathGraph (k + 2)) ⟨j, by omega⟩ inst = 2
    rw [@pathGraph_degree (k + 2) (by omega) ⟨j, by omega⟩ inst]
    dsimp
    split_ifs <;> omega
  have hsweep : ∀ r (hr : 1 ≤ r) (hrk : r ≤ k),
      Plays P (block 0 r) r (block 0 (r - 1) + e r) := by
    intro r hr hrk
    let mid : ℕ → Fin (k + 2) → ℤ := fun t u =>
      if u.1 < t then 1
      else if u.1 = t then 0
      else if u.1 = t + 1 then (if t + 1 < r then 2 else 1)
      else if u.1 < r then 1
      else 0
    have hstep0 : fire P (block 0 r) ⟨0, by omega⟩ = mid 0 := by
      funext u
      unfold fire
      rw [hdeg0]
      by_cases hu0 : u.1 = 0
      · simp [P, block, mid, SimpleGraph.pathGraph_adj, Fin.ext_iff, hu0, show 0 < r by omega]
      · by_cases hu1 : u.1 = 1
        · simp [P, block, mid, SimpleGraph.pathGraph_adj, Fin.ext_iff, hu1]
          split_ifs <;> omega
        · simp [P, block, mid, SimpleGraph.pathGraph_adj, Fin.ext_iff, hu0, hu1,
            show 1 ≠ u.1 by omega]
    have hstep : ∀ t (ht : t < r),
        Plays P (mid t) (r - 1 - t) (block 0 (r - 1) + e r) := by
      intro t
      induction hrem : r - 1 - t generalizing t with
      | zero =>
        intro ht
        have : mid t = block 0 (r - 1) + e r := by
          funext u
          simp only [mid, block, e, Pi.add_apply]
          split_ifs <;> omega
        rw [this]
        exact Plays.nil _
      | succ d ih =>
        intro ht
        have ht1 : 1 ≤ t + 1 := by omega
        have ht2 : t + 1 ≤ k := by omega
        have hfire : fire P (mid t) ⟨t + 1, by omega⟩ = mid (t + 1) := by
          funext u
          unfold fire
          rw [hdeg_mid (t + 1) ht1 ht2]
          simp only [P, mid, SimpleGraph.pathGraph_adj, Fin.ext_iff]
          dsimp
          split_ifs <;> omega
        have htail := ih (t + 1) (by omega) (by omega)
        rw [← hfire] at htail
        exact Plays.cons ⟨t + 1, by omega⟩
          (by rw [hdeg_mid (t + 1) ht1 ht2]; dsimp only [mid]; split_ifs <;> omega) htail
    have htail := hstep 0 (by omega)
    have hplay0 : Plays P (block 0 r) ((r - 1 - 0) + 1) (block 0 (r - 1) + e r) :=
      Plays.cons ⟨0, by omega⟩
        (by rw [hdeg0]; dsimp only [block]; split_ifs <;> omega) (hstep0.symm ▸ htail)
    have heq : (r - 1 - 0) + 1 = r := by omega
    rwa [heq] at hplay0
  have hwave : ∀ r (hr : r ≤ k), Plays P (block 0 r) ((r + 1).choose 2) (block 1 (r + 1)) := by
    intro r
    induction r with
    | zero =>
      intro _
      have heq : block 0 0 = block 1 1 := by
        funext u; simp only [block]; split_ifs <;> omega
      rw [heq]
      exact Plays.nil _
    | succ r ih =>
      intro hr
      have h1 : Plays P (block 0 (r + 1)) (r + 1) (block 0 r + e (r + 1)) := by
        simpa using hsweep (r + 1) (by omega) hr
      have h2 : Plays P (block 0 r + e (r + 1)) ((r + 1).choose 2)
          (block 1 (r + 1) + e (r + 1)) :=
        plays_add_nonneg (ih (by omega)) (fun u => by dsimp only [e]; split_ifs <;> omega)
      have hend : block 1 (r + 1) + e (r + 1) = block 1 (r + 2) := by
        funext u; simp only [block, e, Pi.add_apply]; split_ifs <;> omega
      rw [hend] at h2
      have hlen : (r + 1) + (r + 1).choose 2 = (r + 2).choose 2 := by
        rw [Nat.choose_succ_succ (r + 1) 1, Nat.choose_one_right, add_comm]
      rw [← hlen]
      exact plays_append h1 h2
  have hfull : ∀ j (hj : j ≤ k),
      Plays P (fun u => if u.1 = 0 then (j : ℤ) else 0) ((j + 2).choose 3) (block 1 (j + 1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have heq : (fun u : Fin (k + 2) => if u.1 = 0 then ((0 : ℕ) : ℤ) else 0) = block 1 (0 + 1) := by
        funext u; simp only [block]; split_ifs
        · omega
        · simp
        · omega
        · simp
      rw [heq]
      exact Plays.nil _
    | succ j ih =>
      intro hj
      have hsplit : (fun u : Fin (k + 2) => if u.1 = 0 then ((j + 1 : ℕ) : ℤ) else 0) =
          (fun u : Fin (k + 2) => if u.1 = 0 then (j : ℤ) else 0) + e 0 := by
        funext u; simp only [e, Pi.add_apply]; split_ifs <;> push_cast <;> omega
      have h1 : Plays P ((fun u : Fin (k + 2) => if u.1 = 0 then (j : ℤ) else 0) + e 0)
          ((j + 2).choose 3) (block 1 (j + 1) + e 0) :=
        plays_add_nonneg (ih (by omega)) (fun u => by dsimp only [e]; split_ifs <;> omega)
      have hmid : block 1 (j + 1) + e 0 = block 0 (j + 1) := by
        funext u; simp only [block, e, Pi.add_apply]; split_ifs <;> omega
      rw [hmid] at h1
      have h2 := hwave (j + 1) hj
      have hlen : (j + 2).choose 3 + (j + 2).choose 2 = (j + 3).choose 3 := by
        rw [Nat.choose_succ_succ (j + 2) 2, add_comm]
      rw [hsplit, ← hlen]
      exact plays_append h1 h2
  refine ⟨fun u => if u.1 = 0 then (k : ℤ) else 0, block 1 (k + 1), ?_, ?_, hfull k le_rfl⟩
  · intro u; dsimp only; split_ifs <;> omega
  · have hfn : (fun u : Fin (k + 2) => if u.1 = 0 then (k : ℤ) else 0) =
        fun u => if u = (0 : Fin (k + 2)) then (k : ℤ) else 0 := by
      funext u
      by_cases hu : u = 0
      · subst hu; simp
      · have : u.1 ≠ 0 := fun h => hu (Fin.ext h)
        simp [hu, this]
    rw [hfn, Finset.sum_ite_eq']
    simp

private lemma path_lengths_le (k : ℕ) :
    ∀ l ∈ lengths (SimpleGraph.pathGraph (k + 2)) k, l ≤ (k + 2).choose 3 := by
  rintro l ⟨x, y, hx_nn, hsumx, hplay⟩
  set P := SimpleGraph.pathGraph (k + 2)
  obtain ⟨f, T, hsumf, hy_nn, hsumy, hlap, _, hT_ne, hedge⟩ := exists_firing_data hx_nn hplay
  have hsumy_k : ∑ u : Fin (k + 2), y u = (k : ℤ) := hsumy.trans hsumx
  -- Lemma A: active interval edge-chip count
  have hedge_int : ∀ a b : ℕ, a ≤ b → b < k + 2 →
      (∀ u : Fin (k + 2), a ≤ u.1 → u.1 ≤ b → 0 < f u) →
      ((b - a : ℕ) : ℤ) ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin (k + 2) => a ≤ u.1 ∧ u.1 ≤ b), y u := by
    intro a b hab hbk hall
    let U := Finset.univ.filter (fun u : Fin (k + 2) => a ≤ u.1 ∧ u.1 ≤ b)
    let S : Fin (k + 2) → Finset (Fin (k + 2)) := fun u =>
      Finset.univ.filter fun v => P.Adj u v ∧ 0 < f v ∧ (f u = 0 ∨ T u < T v)
    have hstep1 : ((U.sigma S).card : ℤ) ≤ ∑ u ∈ U, y u := by
      rw [Finset.card_sigma]
      push_cast
      exact Finset.sum_le_sum fun u _ => hedge u
    let φ : ℕ → Sigma (fun _ : Fin (k + 2) => Fin (k + 2)) := fun i =>
      if h : i + 1 < k + 2 then
        let u : Fin (k + 2) := ⟨i, by omega⟩
        let v : Fin (k + 2) := ⟨i + 1, h⟩
        if T u < T v then ⟨u, v⟩ else ⟨v, u⟩
      else ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩
    have hcard : (Finset.Ico a b).card ≤ (U.sigma S).card := by
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro i hi
        obtain ⟨hai, hib⟩ := Finset.mem_Ico.mp hi
        have hi1 : i + 1 < k + 2 := by omega
        let u : Fin (k + 2) := ⟨i, by omega⟩
        let v : Fin (k + 2) := ⟨i + 1, hi1⟩
        have huv : P.Adj u v := by rw [SimpleGraph.pathGraph_adj]; exact Or.inl rfl
        have hfu : 0 < f u := hall u (by dsimp [u]; omega) (by dsimp [u]; omega)
        have hfv : 0 < f v := hall v (by dsimp [v]; omega) (by dsimp [v]; omega)
        have hne : T u ≠ T v := hT_ne u v huv hfu hfv
        dsimp only [φ]
        rw [dif_pos hi1]
        split_ifs with hlt
        · rw [Finset.mem_coe, Finset.mem_sigma]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hfv, Or.inr hlt⟩⟩
        · rw [Finset.mem_coe, Finset.mem_sigma]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, hfu,
              Or.inr (by dsimp [u, v] at hlt hne ⊢; omega)⟩⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁ + 1 < k + 2 := by have := (Finset.mem_Ico.mp hi₁).2; omega
        have h2 : i₂ + 1 < k + 2 := by have := (Finset.mem_Ico.mp hi₂).2; omega
        dsimp only [φ] at heq
        rw [dif_pos h1, dif_pos h2] at heq
        have heq_min := congrArg (fun p : Sigma (fun _ : Fin (k + 2) => Fin (k + 2)) => min p.1.1 p.2.1) heq
        split_ifs at heq_min <;> dsimp at heq_min <;> omega
    have hIco : (Finset.Ico a b).card = b - a := Nat.card_Ico a b
    change ((b - a : ℕ) : ℤ) ≤ ∑ u ∈ U, y u
    omega
  -- Corollary: not all vertices can fire
  have hnot_all : ¬ ∀ u : Fin (k + 2), 0 < f u := by
    intro hall
    have h := hedge_int 0 (k + 1) (by omega) (by omega) (fun u _ _ => hall u)
    have hU : Finset.univ.filter (fun u : Fin (k + 2) => 0 ≤ u.1 ∧ u.1 ≤ k + 1) = Finset.univ := by
      ext u; simp; omega
    rw [hU, hsumy_k] at h
    omega
  -- Explicit Laplacian formula at each vertex
  have hlap_pt : ∀ (u : Fin (k + 2)),
      x u - y u =
        (if h0 : 0 < u.1 then (f u : ℤ) - (f ⟨u.1 - 1, by omega⟩ : ℤ) else 0) +
        (if h1 : u.1 < k + 1 then (f u : ℤ) - (f ⟨u.1 + 1, by omega⟩ : ℤ) else 0) := by
    intro u
    have h0 := hlap u
    dsimp only [P] at h0
    rw [pathGraph_neighborFinset (by omega : 2 ≤ k + 2) u,
      pathGraph_degree (by omega : 2 ≤ k + 2) u] at h0
    by_cases hu0 : u.1 = 0
    · have hk1 : 0 < k + 1 := by omega
      simp [hu0, hk1] at h0 ⊢
      linarith
    · by_cases hu1 : u.1 = k + 1
      · have hpos : 0 < k + 1 := by omega
        simp [hu1, hpos] at h0 ⊢
        linarith
      · have hpos : 0 < u.1 := by omega
        have hlt : u.1 < k + 1 := by omega
        have hne : (⟨u.1 - 1, by omega⟩ : Fin (k + 2)) ≠ ⟨u.1 + 1, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        simp [hu0, hu1, hpos, hlt, Finset.sum_pair hne] at h0 ⊢
        linarith
  -- Telescoping sum of Laplacian on interval [a, b]
  have hlap_sum : ∀ (a b : ℕ) (hab : a ≤ b) (hbk : b < k + 2),
      ∑ u ∈ Finset.univ.filter (fun u : Fin (k + 2) => a ≤ u.1 ∧ u.1 ≤ b), (x u - y u) =
        (if ha : 0 < a then (f ⟨a, by omega⟩ : ℤ) - (f ⟨a - 1, by omega⟩ : ℤ) else 0) +
        (if hb : b < k + 1 then (f ⟨b, by omega⟩ : ℤ) - (f ⟨b + 1, by omega⟩ : ℤ) else 0) := by
    intro a b hab hbk
    induction hlen : b - a generalizing b with
    | zero =>
      have hba : b = a := by omega
      have hsing : Finset.univ.filter (fun u : Fin (k + 2) => a ≤ u.1 ∧ u.1 ≤ b) = {⟨b, hbk⟩} := by
        ext u; simp [Fin.ext_iff]; omega
      rw [hsing, Finset.sum_singleton, hlap_pt ⟨b, hbk⟩]
      subst hba
      rfl
    | succ d ih =>
      have hsplit : Finset.univ.filter (fun u : Fin (k + 2) => a ≤ u.1 ∧ u.1 ≤ b) =
          insert ⟨b, hbk⟩ (Finset.univ.filter (fun u : Fin (k + 2) => a ≤ u.1 ∧ u.1 ≤ b - 1)) := by
        ext u; simp [Fin.ext_iff]; omega
      have hnotmem : ⟨b, hbk⟩ ∉ Finset.univ.filter (fun u : Fin (k + 2) => a ≤ u.1 ∧ u.1 ≤ b - 1) := by
        simp; omega
      rw [hsplit, Finset.sum_insert hnotmem, ih (b - 1) (by omega) (by omega) (by omega),
        hlap_pt ⟨b, hbk⟩]
      have hbpos : 0 < b := by omega
      have hbm1 : b - 1 < k + 1 := by omega
      have hfeq : (⟨b - 1 + 1, by omega⟩ : Fin (k + 2)) = ⟨b, hbk⟩ := by ext; dsimp; omega
      simp only [hbpos, hbm1, ↓reduceDIte, hfeq]
      ring
  -- Single maximal fired interval bound
  have hcomp_bound : ∀ (a b : ℕ) (hab : a ≤ b) (hbk : b < k + 2),
      (∀ u : Fin (k + 2), a ≤ u.1 → u.1 ≤ b → 0 < f u) →
      (a = 0 ∨ ∀ ha : 0 < a, f ⟨a - 1, by omega⟩ = 0) →
      (b = k + 1 ∨ ∀ hb : b < k + 1, f ⟨b + 1, by omega⟩ = 0) →
      ∑ u ∈ Finset.univ.filter (fun u : Fin (k + 2) => a ≤ u.1 ∧ u.1 ≤ b), f u ≤
        ((∑ u ∈ Finset.univ.filter (fun u : Fin (k + 2) => a ≤ u.1 ∧ u.1 ≤ b), x u).toNat + 2).choose 3 := by
    intro a b hab hbk hall hleft hright
    let U := Finset.univ.filter (fun u : Fin (k + 2) => a ≤ u.1 ∧ u.1 ≤ b)
    set kC : ℕ := (∑ u ∈ U, x u).toNat
    have hkC_nn : 0 ≤ ∑ u ∈ U, x u := Finset.sum_nonneg fun u _ => hx_nn u
    have hkC_eq : (kC : ℤ) = ∑ u ∈ U, x u := Int.toNat_of_nonneg hkC_nn
    by_cases hbr : b < k + 1
    · have hfb1 : f ⟨b + 1, by omega⟩ = 0 := (hright.resolve_left (by omega)) hbr
      have hdiff : ∀ j (hj1 : a ≤ j) (hj2 : j ≤ b),
          (f ⟨j, by omega⟩ : ℤ) - (f ⟨j + 1, by omega⟩ : ℤ) ≤ (kC : ℤ) - ((j - a : ℕ) : ℤ) := by
        intro j hj1 hj2
        have hsum := hlap_sum a j hj1 (by omega)
        have hjk1 : j < k + 1 := by omega
        simp only [hjk1, ↓reduceDIte] at hsum
        have hleft_nn : 0 ≤ if ha : 0 < a then (f ⟨a, by omega⟩ : ℤ) - (f ⟨a - 1, by omega⟩ : ℤ) else 0 := by
          split_ifs with ha
          · have hfa1 : f ⟨a - 1, by omega⟩ = 0 := (hleft.resolve_left (by omega)) ha
            rw [hfa1]; omega
          · exact le_refl 0
        have hx_le : ∑ u ∈ Finset.univ.filter (fun u : Fin (k + 2) => a ≤ u.1 ∧ u.1 ≤ j), x u ≤
            (kC : ℤ) := by
          rw [hkC_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun u hu => by simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega)
            (fun u _ _ => hx_nn u)
        have hy_ge := hedge_int a j hj1 (by omega) (fun u h1 h2 => hall u h1 (by omega))
        rw [Finset.sum_sub_distrib] at hsum
        linarith
      have hba_lt : b - a < kC := by
        have h := hdiff b hab le_rfl
        rw [hfb1] at h
        have hfb_pos : 0 < f ⟨b, hbk⟩ := hall ⟨b, hbk⟩ hab le_rfl
        omega
      have hfi_le : ∀ i (hi1 : a ≤ i) (hi2 : i ≤ b),
          f ⟨i, by omega⟩ ≤ ∑ r ∈ Finset.Ico (i - a) kC, (kC - r) := by
        intro i hi1 hi2
        have htele : (f ⟨i, by omega⟩ : ℤ) =
            ∑ j ∈ Finset.Icc i b,
              (if h : j < k + 1 then (f ⟨j, by omega⟩ : ℤ) - (f ⟨j + 1, by omega⟩ : ℤ) else 0) := by
          induction hrem : b - i generalizing i with
          | zero =>
            have hib : i = b := by omega
            subst hib
            rw [Finset.Icc_self, Finset.sum_singleton, dif_pos hbr, hfb1]
            simp
          | succ d ih =>
            have hsplit : Finset.Icc i b = insert i (Finset.Icc (i + 1) b) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp), ← ih (i + 1) (by omega) (by omega) (by omega)]
            have hik1 : i < k + 1 := by omega
            simp only [hik1, ↓reduceDIte]
            ring
        have hle_z : (f ⟨i, by omega⟩ : ℤ) ≤ ∑ r ∈ Finset.Ico (i - a) (b - a + 1), ((kC - r : ℕ) : ℤ) := by
          rw [htele]
          have hbij : ∑ r ∈ Finset.Ico (i - a) (b - a + 1), ((kC - r : ℕ) : ℤ) =
              ∑ j ∈ Finset.Icc i b, ((kC - (j - a) : ℕ) : ℤ) := by
            refine Finset.sum_nbij (· + a) ?_ ?_ ?_ ?_
            · intro r hr; simp only [Finset.mem_Ico, Finset.mem_Icc] at hr ⊢; omega
            · intro r₁ _ r₂ _ h; dsimp at h; omega
            · intro j hj; exact ⟨j - a, Finset.mem_Ico.mpr (by have := Finset.mem_Icc.mp hj; omega),
                by dsimp; have := Finset.mem_Icc.mp hj; omega⟩
            · intro r _; simp
          rw [hbij]
          refine Finset.sum_le_sum fun j hj => ?_
          have hjI := Finset.mem_Icc.mp hj
          have hjk1 : j < k + 1 := by omega
          simp only [hjk1, ↓reduceDIte]
          have h := hdiff j (by omega) hjI.2
          have hja : j - a ≤ kC := by omega
          omega
        have hle_nat : f ⟨i, by omega⟩ ≤ ∑ r ∈ Finset.Ico (i - a) (b - a + 1), (kC - r) := by
          exact_mod_cast hle_z
        exact le_trans hle_nat (Finset.sum_le_sum_of_subset
          (Finset.Ico_subset_Ico_right (by omega)))
      calc ∑ u ∈ U, f u
          = ∑ s ∈ Finset.range (b - a + 1), if hs : a + s < k + 2 then f ⟨a + s, hs⟩ else 0 := by
            refine Finset.sum_nbij (fun u => u.1 - a) ?_ ?_ ?_ ?_
            · intro u hu; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_range] at hu ⊢; omega
            · intro u₁ hu₁ u₂ hu₂ h
              simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
              dsimp at h; ext; omega
            · intro s hs
              have hslt := Finset.mem_range.mp hs
              exact ⟨⟨a + s, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
                by dsimp; omega⟩
            · intro u hu
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              have hlt : a + (u.1 - a) < k + 2 := by omega
              rw [dif_pos hlt]
              congr 1; ext; dsimp; omega
        _ ≤ ∑ s ∈ Finset.range (b - a + 1), ∑ r ∈ Finset.Ico s kC, (kC - r) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hslt := Finset.mem_range.mp hs
            have hlt : a + s < k + 2 := by omega
            rw [dif_pos hlt]
            simpa [Nat.add_sub_cancel_left] using hfi_le (a + s) (by omega) (by omega)
        _ ≤ ∑ s ∈ Finset.range kC, ∑ r ∈ Finset.Ico s kC, (kC - r) :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        _ = (kC + 2).choose 3 := sum_tri_eq_choose3 kC
    · -- Mirror case: b = k + 1, so 0 < a (cannot have a = 0 and b = k + 1)
      have hb_eq : b = k + 1 := by omega
      have ha_pos : 0 < a := by
        by_contra ha0
        have : a = 0 := by omega
        exact hnot_all fun u => hall u (by omega) (by omega)
      have hfa1 : f ⟨a - 1, by omega⟩ = 0 := (hleft.resolve_left (by omega)) ha_pos
      have hdiff : ∀ j (hj1 : a ≤ j) (hj2 : j ≤ b),
          (f ⟨j, by omega⟩ : ℤ) - (f ⟨j - 1, by omega⟩ : ℤ) ≤ (kC : ℤ) - ((b - j : ℕ) : ℤ) := by
        intro j hj1 hj2
        have hsum := hlap_sum j b hj2 hbk
        have hjpos : 0 < j := by omega
        have hbnot : ¬ b < k + 1 := by omega
        simp only [hjpos, hbnot, ↓reduceDIte, add_zero] at hsum
        have hx_le : ∑ u ∈ Finset.univ.filter (fun u : Fin (k + 2) => j ≤ u.1 ∧ u.1 ≤ b), x u ≤
            (kC : ℤ) := by
          rw [hkC_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun u hu => by simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega)
            (fun u _ _ => hx_nn u)
        have hy_ge := hedge_int j b hj2 hbk (fun u h1 h2 => hall u (by omega) h2)
        rw [Finset.sum_sub_distrib] at hsum
        linarith
      have hba_lt : b - a < kC := by
        have h := hdiff a le_rfl hab
        rw [hfa1] at h
        have hfa_pos : 0 < f ⟨a, by omega⟩ := hall ⟨a, by omega⟩ le_rfl hab
        omega
      have hfi_le : ∀ i (hi1 : a ≤ i) (hi2 : i ≤ b),
          f ⟨i, by omega⟩ ≤ ∑ r ∈ Finset.Ico (b - i) kC, (kC - r) := by
        intro i hi1 hi2
        have htele : (f ⟨i, by omega⟩ : ℤ) =
            ∑ j ∈ Finset.Icc a i,
              (if h : 0 < j ∧ j < k + 2 then (f ⟨j, h.2⟩ : ℤ) - (f ⟨j - 1, by omega⟩ : ℤ) else 0) := by
          induction hrem : i - a generalizing i with
          | zero =>
            have hia : i = a := by omega
            subst hia
            have hi_cond : 0 < i ∧ i < k + 2 := ⟨ha_pos, by omega⟩
            rw [Finset.Icc_self, Finset.sum_singleton, dif_pos hi_cond, hfa1]
            simp
          | succ d ih =>
            have hsplit : Finset.Icc a i = insert i (Finset.Icc a (i - 1)) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp; omega), ← ih (i - 1) (by omega) (by omega) (by omega)]
            have hicond : 0 < i ∧ i < k + 2 := ⟨by omega, by omega⟩
            rw [dif_pos hicond]
            ring
        have hle_z : (f ⟨i, by omega⟩ : ℤ) ≤ ∑ r ∈ Finset.Ico (b - i) (b - a + 1), ((kC - r : ℕ) : ℤ) := by
          rw [htele]
          have hbij : ∑ r ∈ Finset.Ico (b - i) (b - a + 1), ((kC - r : ℕ) : ℤ) =
              ∑ j ∈ Finset.Icc a i, ((kC - (b - j) : ℕ) : ℤ) := by
            refine Finset.sum_nbij (fun r => b - r) ?_ ?_ ?_ ?_
            · intro r hr; simp only [Finset.mem_Ico, Finset.mem_Icc] at hr ⊢; omega
            · intro r₁ hr₁ r₂ hr₂ h
              simp only [Finset.mem_coe, Finset.mem_Ico] at hr₁ hr₂
              dsimp at h; omega
            · intro j hj
              have hjI := Finset.mem_Icc.mp hj
              exact ⟨b - j, Finset.mem_Ico.mpr (by omega), by dsimp; omega⟩
            · intro r hr
              have hrI := Finset.mem_Ico.mp hr
              congr 2; omega
          rw [hbij]
          refine Finset.sum_le_sum fun j hj => ?_
          have hjI := Finset.mem_Icc.mp hj
          have hjcond : 0 < j ∧ j < k + 2 := ⟨by omega, by omega⟩
          rw [dif_pos hjcond]
          have h := hdiff j hjI.1 (by omega)
          have hbj : b - j ≤ kC := by omega
          omega
        have hle_nat : f ⟨i, by omega⟩ ≤ ∑ r ∈ Finset.Ico (b - i) (b - a + 1), (kC - r) := by
          exact_mod_cast hle_z
        exact le_trans hle_nat (Finset.sum_le_sum_of_subset
          (Finset.Ico_subset_Ico_right (by omega)))
      calc ∑ u ∈ U, f u
          = ∑ s ∈ Finset.range (b - a + 1), f ⟨b - s, by omega⟩ := by
            refine Finset.sum_nbij (fun u => b - u.1) ?_ ?_ ?_ ?_
            · intro u hu; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_range] at hu ⊢; omega
            · intro u₁ hu₁ u₂ hu₂ h
              simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
              dsimp at h; ext; omega
            · intro s hs
              have hslt := Finset.mem_range.mp hs
              exact ⟨⟨b - s, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
                by dsimp; omega⟩
            · intro u hu
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              congr 1; ext; dsimp; omega
        _ ≤ ∑ s ∈ Finset.range (b - a + 1), ∑ r ∈ Finset.Ico s kC, (kC - r) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hslt := Finset.mem_range.mp hs
            have := hfi_le (b - s) (by omega) (by omega)
            rwa [show b - (b - s) = s by omega] at this
        _ ≤ ∑ s ∈ Finset.range kC, ∑ r ∈ Finset.Ico s kC, (kC - r) :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        _ = (kC + 2).choose 3 := sum_tri_eq_choose3 kC
  -- Strong induction on prefix [0, N)
  have hprefix : ∀ N : ℕ, N ≤ k + 2 →
      (N = k + 2 ∨ ∀ hN : N < k + 2, f ⟨N, hN⟩ = 0) →
      ∑ u ∈ Finset.univ.filter (fun u : Fin (k + 2) => u.1 < N), f u ≤
        ((∑ u ∈ Finset.univ.filter (fun u : Fin (k + 2) => u.1 < N), x u).toNat + 2).choose 3 := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro hNle hclosed
      by_cases hN0 : N = 0
      · subst hN0; simp
      · by_cases hlast0 : f ⟨N - 1, by omega⟩ = 0
        · have hsub_f : ∑ u ∈ Finset.univ.filter (fun u : Fin (k + 2) => u.1 < N), f u =
              ∑ u ∈ Finset.univ.filter (fun u : Fin (k + 2) => u.1 < N - 1), f u := by
            have hsplit : Finset.univ.filter (fun u : Fin (k + 2) => u.1 < N) =
                insert ⟨N - 1, by omega⟩ (Finset.univ.filter (fun u : Fin (k + 2) => u.1 < N - 1)) := by
              ext u; simp [Fin.ext_iff]; omega
            rw [hsplit, Finset.sum_insert (by simp), hlast0, zero_add]
          have hsub_x : (∑ u ∈ Finset.univ.filter (fun u : Fin (k + 2) => u.1 < N - 1), x u).toNat ≤
              (∑ u ∈ Finset.univ.filter (fun u : Fin (k + 2) => u.1 < N), x u).toNat := by
            have hle : ∑ u ∈ Finset.univ.filter (fun u : Fin (k + 2) => u.1 < N - 1), x u ≤
                ∑ u ∈ Finset.univ.filter (fun u : Fin (k + 2) => u.1 < N), x u :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun u hu => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega)
                (fun u _ _ => hx_nn u)
            omega
          rw [hsub_f]
          exact le_trans (ih (N - 1) (by omega) (by omega) (Or.inr fun _ => hlast0))
            (Nat.choose_le_choose 3 (by omega))
        · -- Find leftmost start a of active component ending at N - 1
          have hex : ∃ a, ∃ ha : a ≤ N - 1,
              (∀ u : Fin (k + 2), a ≤ u.1 → u.1 ≤ N - 1 → 0 < f u) ∧
              (a = 0 ∨ ∀ ha0 : 0 < a, f ⟨a - 1, by omega⟩ = 0) := by
            have hfind : ∀ m, ∀ hm : m ≤ N - 1,
                (∀ u : Fin (k + 2), m ≤ u.1 → u.1 ≤ N - 1 → 0 < f u) →
                ∃ a, ∃ ha : a ≤ m, (∀ u : Fin (k + 2), a ≤ u.1 → u.1 ≤ N - 1 → 0 < f u) ∧
                  (a = 0 ∨ ∀ ha0 : 0 < a, f ⟨a - 1, by omega⟩ = 0) := by
              intro m
              induction m with
              | zero => intro _ hall; exact ⟨0, le_rfl, hall, Or.inl rfl⟩
              | succ m ihm =>
                intro hmle hall
                by_cases hprev : f ⟨m, by omega⟩ = 0
                · exact ⟨m + 1, le_rfl, hall, Or.inr fun _ => hprev⟩
                · obtain ⟨a, ha1, ha2, ha3⟩ := ihm (by omega) fun u hu1 hu2 => by
                    by_cases hum : u.1 = m
                    · have : u = ⟨m, by omega⟩ := by ext; exact hum
                      rw [this]; omega
                    · exact hall u (by omega) hu2
                  exact ⟨a, by omega, ha2, ha3⟩
            exact hfind (N - 1) le_rfl fun u hu1 hu2 => by
              have : u = ⟨N - 1, by omega⟩ := by ext; dsimp; omega
              rw [this]; omega
          obtain ⟨a, ha_le, ha_all, ha_left⟩ := hex
          have hright : N - 1 = k + 1 ∨ ∀ hb : N - 1 < k + 1, f ⟨N - 1 + 1, by omega⟩ = 0 := by
            rcases hclosed with rfl | h0
            · exact Or.inl (by omega)
            · right; intro hb
              have hNlt : N < k + 2 := by omega
              have heq : (⟨N - 1 + 1, by omega⟩ : Fin (k + 2)) = ⟨N, hNlt⟩ := by ext; dsimp; omega
              rw [heq]; exact h0 hNlt
          have hcomp := hcomp_bound a (N - 1) ha_le (by omega) ha_all ha_left hright
          by_cases ha0 : a = 0
          · subst ha0
            have hset : Finset.univ.filter (fun u : Fin (k + 2) => u.1 < N) =
                Finset.univ.filter (fun u : Fin (k + 2) => 0 ≤ u.1 ∧ u.1 ≤ N - 1) := by
              ext u; simp; omega
            simpa [hset] using hcomp
          · have hfa1 : f ⟨a - 1, by omega⟩ = 0 := (ha_left.resolve_left ha0) (by omega)
            have hpre := ih (a - 1) (by omega) (by omega) (Or.inr fun _ => hfa1)
            set S_all := Finset.univ.filter (fun u : Fin (k + 2) => u.1 < N)
            set S_pre := Finset.univ.filter (fun u : Fin (k + 2) => u.1 < a - 1)
            set S_mid := Finset.univ.filter (fun u : Fin (k + 2) => a ≤ u.1 ∧ u.1 ≤ N - 1)
            have hdisj : Disjoint S_pre S_mid := by
              rw [Finset.disjoint_left]
              intro u h1 h2
              simp only [S_pre, S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              omega
            have hpart : S_all = insert ⟨a - 1, by omega⟩ (S_pre ∪ S_mid) := by
              ext u
              simp only [S_all, S_pre, S_mid, Finset.mem_insert, Finset.mem_union,
                Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
              omega
            have hnotmem : ⟨a - 1, by omega⟩ ∉ S_pre ∪ S_mid := by
              simp only [S_pre, S_mid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and]
              omega
            have hsum_f : ∑ u ∈ S_all, f u = (∑ u ∈ S_pre, f u) + (∑ u ∈ S_mid, f u) := by
              rw [hpart, Finset.sum_insert hnotmem, hfa1, zero_add, Finset.sum_union hdisj]
            have hsum_x : (∑ u ∈ S_pre, x u).toNat + (∑ u ∈ S_mid, x u).toNat ≤
                (∑ u ∈ S_all, x u).toNat := by
              have h1 : (∑ u ∈ S_pre, x u) + (∑ u ∈ S_mid, x u) ≤ ∑ u ∈ S_all, x u := by
                rw [hpart, Finset.sum_insert hnotmem, Finset.sum_union hdisj]
                linarith [hx_nn ⟨a - 1, by omega⟩]
              have hp_nn : 0 ≤ ∑ u ∈ S_pre, x u := Finset.sum_nonneg fun u _ => hx_nn u
              have hm_nn : 0 ≤ ∑ u ∈ S_mid, x u := Finset.sum_nonneg fun u _ => hx_nn u
              omega
            rw [hsum_f]
            exact le_trans (Nat.add_le_add hpre hcomp)
              (le_trans (choose3_superadd _ _) (Nat.choose_le_choose 3 (by omega)))
  have hfinal := hprefix (k + 2) le_rfl (Or.inl rfl)
  have huniv : Finset.univ.filter (fun u : Fin (k + 2) => u.1 < k + 2) = Finset.univ := by
    ext u; simp
  rw [huniv, hsumf, hsumx] at hfinal
  simpa using hfinal

private lemma star_lengths_isGreatest (k : ℕ) :
    IsGreatest (lengths (SimpleGraph.starGraph (0 : Fin (k + 2))) k) k := by
  set S := SimpleGraph.starGraph (0 : Fin (k + 2))
  have hdeg0 : ∀ {inst : Fintype (S.neighborSet 0)}, @SimpleGraph.degree _ S 0 inst = k + 1 := by
    intro inst
    simpa [S] using @starGraph_degree k 0 inst
  have hdeg_leaf : ∀ (u : Fin (k + 2)) {inst : Fintype (S.neighborSet u)},
      u ≠ 0 → @SimpleGraph.degree _ S u inst = 1 := by
    intro u inst hu
    rw [@starGraph_degree k u inst, if_neg hu]
  constructor
  · let v1 : Fin (k + 2) := ⟨1, by omega⟩
    have hv1 : v1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [v1] at this
    have hplay : ∀ j (hj : j ≤ k),
        Plays S (fun u => if u = v1 then (k : ℤ) else 0) j
          (fun u => if u = v1 then (k - j : ℤ) else if u = 0 then (j : ℤ) else 0) := by
      intro j
      induction j with
      | zero =>
        intro _
        have : (fun u : Fin (k + 2) => if u = v1 then (k - (0 : ℕ) : ℤ) else if u = 0 then ((0 : ℕ) : ℤ) else 0) =
            (fun u => if u = v1 then (k : ℤ) else 0) := by
          funext u; split_ifs <;> simp
        rw [this]
        exact Plays.nil _
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hfire : fire S (fun u => if u = v1 then (k - (j : ℕ) : ℤ) else if u = 0 then (j : ℕ) else 0) v1 =
            (fun u => if u = v1 then (k - ((j + 1 : ℕ) : ℤ)) else if u = 0 then ((j + 1 : ℕ) : ℤ) else 0) := by
          funext u
          unfold fire
          rw [hdeg_leaf v1 hv1]
          simp only [S, SimpleGraph.starGraph_adj]
          by_cases hu1 : u = v1
          · subst hu1; simp [hv1]; ring
          · by_cases hu0 : u = 0
            · subst hu0; simp [hu1, hv1]
            · simp [hu1, hu0, hv1]
        have hsnoc : Plays S (fun u => if u = v1 then (k : ℤ) else 0) (j + 1)
            (fire S (fun u => if u = v1 then (k - (j : ℕ) : ℤ) else if u = 0 then (j : ℕ) else 0) v1) :=
          plays_append hprev (Plays.cons v1 (by rw [hdeg_leaf v1 hv1]; simp; omega) (Plays.nil _))
        rwa [hfire] at hsnoc
    refine ⟨fun u => if u = v1 then (k : ℤ) else 0, _, ?_, by simp, hplay k le_rfl⟩
    intro u; dsimp only; split_ifs <;> omega
  · rintro l ⟨x, y, hx_nn, hsumx, hplay⟩
    have hinv : ∀ {a b : Fin (k + 2) → ℤ} {m : ℕ},
        Plays S a m b → (∀ u, 0 ≤ a u) → (∑ u, a u) = (k : ℤ) →
        (∀ u, 0 ≤ b u) ∧ (∑ u, b u) = (k : ℤ) ∧ b 0 = a 0 + (m : ℤ) := by
      intro a b m h
      induction h with
      | nil a => intro ha hs; exact ⟨ha, hs, by simp⟩
      | @cons a b m v hleg _ ih =>
        intro ha hs
        have hv0 : v ≠ 0 := by
          intro hv; subst hv
          rw [hdeg0] at hleg
          have hle : a 0 ≤ ∑ u, a u :=
            Finset.single_le_sum (fun u _ => ha u) (Finset.mem_univ 0)
          omega
        have hfa_nn := fire_nonneg ha hleg
        have hfa_sum : ∑ u, fire S a v u = (k : ℤ) := (sum_fire S a v).trans hs
        obtain ⟨hb_nn, hb_sum, hb0⟩ := ih hfa_nn hfa_sum
        have hfire0 : fire S a v 0 = a 0 + 1 := by
          unfold fire
          have hadj : S.Adj v 0 := by simp [S, SimpleGraph.starGraph_adj, hv0]
          simp [hv0.symm, hadj]
        refine ⟨hb_nn, hb_sum, ?_⟩
        rw [hb0, hfire0]
        push_cast
        ring
    obtain ⟨hy_nn, hy_sum, hy0⟩ := hinv hplay hx_nn hsumx
    have hle : y 0 ≤ ∑ u, y u := Finset.single_le_sum (fun u _ => hy_nn u) (Finset.mem_univ 0)
    have hx0 := hx_nn 0
    omega

theorem OMA.solution : type_of% @OMA.S_mo_178545.main := by
  intro k
  exact ⟨criticalOrder_eq_one_of_isTree _ (pathGraph_isTree k),
    criticalOrder_eq_one_of_isTree _ (starGraph_isTree k),
    ⟨path_lengths_mem k, path_lengths_le k⟩,
    star_lengths_isGreatest k⟩
