import OMAStatements.S_mo_160801

open SimpleGraph
open scoped BigOperators

namespace OMA

lemma ogLoop {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hg : ∀ (v : V) (p : G.Walk v v), p.IsCycle → Odd p.length → k ≤ p.length)
    (n : ℕ) : ∀ (v : V) (p : G.Walk v v), p.length = n → Odd p.length → k ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v p hp ho
    have h3 : 3 ≤ p.length := by
      have hn : p.length ≠ 1 := by
        cases p with
        | nil => simp
        | cons h q =>
          cases q with
          | nil => exact (h.ne rfl).elim
          | cons h' q => simp
      rw [Nat.odd_iff] at ho
      omega
    by_cases ht : p.tail.IsPath
    · exact hp ▸ hg v p (Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨ht, h3⟩) ho
    rw [← Walk.IsPath.getVert_injOn_iff] at ht
    simp only [Set.InjOn, Set.mem_ofPred_eq, not_forall] at ht
    obtain ⟨i, hi, j, hj, he, hn⟩ := ht
    have split : ∀ a b : ℕ, 0 < a → a < b → b ≤ p.length → p.getVert a = p.getVert b → k ≤ n := by
      intro a b ha hab hb heq
      let q := (p.drop a).take (b - a)
      have qe : (p.drop a).getVert (b - a) = p.getVert a := by
        rw [Walk.drop_getVert, show a + (b - a) = b by omega, heq]
      let c : G.Walk (p.getVert a) (p.getVert a) := q.copy rfl qe
      let d : G.Walk v v := (p.take a).append ((p.drop b).copy heq.symm rfl)
      have hc : c.length = b - a := by simp [c, q, min_eq_left (show b - a ≤ p.length - a by omega)]
      have hd : d.length = a + (p.length - b) := by simp [d, min_eq_left (show a ≤ p.length by omega)]
      rw [Nat.odd_iff] at ho
      by_cases hodd : Odd c.length
      · exact (ih c.length (by omega) _ c rfl hodd).trans (by omega)
      · have hodd' : Odd d.length := by rw [Nat.odd_iff] at hodd ⊢; omega
        exact (ih d.length (by omega) _ d rfl hodd').trans (by omega)
    simp only [Walk.length_tail] at hi hj
    simp only [Walk.getVert_tail] at he
    rcases lt_or_gt_of_ne hn with hij | hji
    · exact split (i+1) (j+1) (by omega) (by omega) (by omega) he
    · exact split (j+1) (i+1) (by omega) (by omega) (by omega) he.symm

lemma ogParity {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hg : ∀ (v : V) (p : G.Walk v v), p.IsCycle → Odd p.length → k ≤ p.length)
    {a x y : V} (hxy : G.Adj x y) (hx : G.Reachable a x) (hy : G.Reachable a y)
    (hb : G.dist a x + G.dist a y + 1 < k) : G.dist a x % 2 ≠ G.dist a y % 2 := by
  obtain ⟨p, hp⟩ := hx.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hy.exists_walk_length_eq_dist
  let w := (p.concat hxy).append q.reverse
  have hw : w.length = G.dist a x + 1 + G.dist a y := by simp [w, hp, hq]
  intro he
  have hodd : Odd w.length := by rw [Nat.odd_iff, hw]; omega
  have := ogLoop hg w.length a w rfl hodd
  omega

lemma ogGeo {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hp : p.length = G.dist a b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j-i := by
  let w := (p.drop i).take (j-i)
  have he : (p.drop i).getVert (j-i) = p.getVert j := by
    rw [Walk.drop_getVert, show i+(j-i) = j by omega]
  let m := w.copy rfl he
  have hm : m.length = j-i := by simp [m, w, min_eq_left (show j-i ≤ p.length-i by omega)]
  have h1 := G.dist_le m
  rw [hm] at h1
  obtain ⟨q, hq⟩ := (show G.Reachable (p.getVert i) (p.getVert j) from ⟨m⟩).exists_walk_length_eq_dist
  have h2 := G.dist_le ((p.take i).append (q.append (p.drop j)))
  simp [hq, min_eq_left (show i ≤ p.length by omega)] at h2
  omega

lemma ogAdjDists {V : Type*} {G : SimpleGraph V} {a x y : V}
    (h : G.Adj x y) (hx : G.Reachable a x) :
    G.Reachable a y ∧ G.dist a y ≤ G.dist a x + 1 := by
  obtain ⟨p, hp⟩ := hx.exists_walk_length_eq_dist
  exact ⟨⟨p.concat h⟩, by simpa [hp] using G.dist_le (p.concat h)⟩

lemma ogBallMass {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k t : ℕ) (hd : ∀ v, Fintype.card V ≤ 100*k*G.degree v)
    {a b : V} (hr : G.Reachable a b) (hb : 3*t ≤ G.dist a b) :
    t * Fintype.card V ≤ (100*k) *
      (by classical exact Finset.univ.filter (fun x => G.Reachable a x ∧ G.dist a x ≤ 3*t) : Finset V).card := by
  classical
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  let f (i : ℕ) := G.neighborFinset (p.getVert (3*i))
  have hdisj : (↑(Finset.range t) : Set ℕ).PairwiseDisjoint f := by
    intro i hi j hj hij
    have hi' : i < t := Finset.mem_range.mp hi
    have hj' : j < t := Finset.mem_range.mp hj
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx' : G.Adj (p.getVert (3*i)) x := (G.mem_neighborFinset _ _).mp hx
    have hy' : G.Adj (p.getVert (3*j)) x := (G.mem_neighborFinset _ _).mp hy
    have hwalk := G.dist_le (hx'.toWalk.concat hy'.symm)
    have hwalk' := G.dist_le (hy'.toWalk.concat hx'.symm)
    simp at hwalk hwalk'
    rcases lt_or_gt_of_ne hij with h | h
    · rw [ogGeo p hp (show 3*i ≤ 3*j by omega) (show 3*j ≤ p.length by omega)] at hwalk
      omega
    · rw [ogGeo p hp (show 3*j ≤ 3*i by omega) (show 3*i ≤ p.length by omega)] at hwalk'
      omega
  have hsub : (Finset.range t).biUnion f ⊆ Finset.univ.filter
      (fun x => G.Reachable a x ∧ G.dist a x ≤ 3*t) := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := Finset.mem_biUnion.mp hx
    have hi' := Finset.mem_range.mp hi
    have hix' : G.Adj (p.getVert (3*i)) x := (G.mem_neighborFinset _ _).mp hix
    let q := (p.take (3*i)).concat hix'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨q⟩, (G.dist_le q).trans (by
      simp [q, min_eq_left (show 3*i ≤ p.length by omega)]
      omega)⟩⟩
  have hs := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hs
  have hdeg : ∀ i ∈ Finset.range t, Fintype.card V ≤ (100*k) * (f i).card := by
    intro i hi
    simpa [f, SimpleGraph.card_neighborFinset_eq_degree] using hd (p.getVert (3*i))
  have hh := Finset.sum_le_sum hdeg
  rw [← Finset.mul_sum] at hh
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hh
  exact hh.trans (Nat.mul_le_mul_left _ hs)

lemma ogSum {ι V : Type*} [Fintype V] [DecidableEq V] (A : Finset ι) (f : ι → Finset V)
    (h : (↑A : Set ι).PairwiseDisjoint f) : ∑ a ∈ A, (f a).card ≤ Fintype.card V := by
  rw [← Finset.card_biUnion h]
  exact Finset.card_le_univ _

lemma ogMaxPack {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    ∃ A : Finset V,
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Reachable a b → r < G.dist a b) ∧
      (∀ x : V, ∃ a ∈ A, G.Reachable a x ∧ G.dist a x ≤ r) := by
  classical
  let P (A : Finset V) := ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Reachable a b → r < G.dist a b
  let U := (Finset.univ : Finset V).powerset.filter P
  have hn : U.Nonempty := ⟨∅, by simp [U, P]⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image U Finset.card hn
  have hP : P A := (Finset.mem_filter.mp hA).2
  refine ⟨A, hP, ?_⟩
  intro x
  by_contra! hx
  have hnA : x ∉ A := by
    intro ha
    have := hx x ha (SimpleGraph.Reachable.refl x)
    simp at this
  have hPx : P (insert x A) := by
    intro a ha b hb hab hr
    rcases Finset.mem_insert.mp ha with ea | ha'
    · subst a
      rcases Finset.mem_insert.mp hb with eb | hb'
      · exact (hab eb.symm).elim
      · rw [G.dist_comm]; exact hx b hb' hr.symm
    · rcases Finset.mem_insert.mp hb with eb | hb'
      · subst b
        exact hx a ha' hr
      · exact hP a ha' b hb' hab hr
  have hm := hmax (insert x A) (by simp [U, hPx])
  simp [Finset.card_insert_of_notMem hnA] at hm

lemma ogThin {V : Type*} [Fintype V] (G : SimpleGraph V) (a : V) (t : ℕ) (ht : 0 < t) :
    ∃ r : ℕ, 6*t < r ∧ r ≤ 7*t ∧
      t * (@Finset.filter V (fun x => G.Reachable a x ∧ G.dist a x = r)
        (fun x => Classical.propDecidable _) Finset.univ).card ≤ Fintype.card V := by
  classical
  let f (i : ℕ) := @Finset.filter V (fun x => G.Reachable a x ∧ G.dist a x = 6*t+1+i)
    (fun x => Classical.propDecidable _) Finset.univ
  have hd : (↑(Finset.range t) : Set ℕ).PairwiseDisjoint f := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    have hi := ((@Finset.mem_filter V _ (fun x => Classical.propDecidable _) _ _).mp hvi).2.2
    have hj := ((@Finset.mem_filter V _ (fun x => Classical.propDecidable _) _ _).mp hvj).2.2
    exact hij (by omega)
  have hs := ogSum _ _ hd
  by_contra! h
  have hb : ∀ i ∈ Finset.range t, Fintype.card V + 1 ≤ t * (f i).card := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact h (6*t+1+i) (by omega) (by omega)
  have hsum := Finset.sum_le_sum hb
  rw [← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hh := (Nat.mul_le_mul_left t hs)
  have hbad : t * (Fintype.card V + 1) ≤ t * Fintype.card V := hsum.trans hh
  have hn' := Nat.le_of_mul_le_mul_left hbad ht
  omega

lemma ogPickEq {V : Type*} {P Q : V → Prop} (hP : ∃ v, P v) (hQ : ∃ v, Q v)
    (h : P = Q) : hP.choose = hQ.choose := by
  subst Q
  rfl

lemma ogColor {V : Type*} {G : SimpleGraph V} {k : ℕ} {S A : Finset V} {r : V → ℕ}
    (hcover : ∀ x : V, ∃ a ∈ A, G.Reachable a x ∧ G.dist a x < r a)
    (hbd : ∀ a ∈ A, 2*r a+1 < k)
    (hsep : ∀ a ∈ A, ∀ x, G.Reachable a x → G.dist a x = r a → x ∈ S)
    (hpar : ∀ {a x y : V}, G.Adj x y → G.Reachable a x → G.Reachable a y →
      G.dist a x + G.dist a y + 1 < k → G.dist a x % 2 ≠ G.dist a y % 2) :
    (G.induce ((S : Set V)ᶜ)).IsBipartite := by
  classical
  let f (x : V) := (hcover x).choose
  refine ⟨⟨fun x => ⟨G.dist (f x.val) x.val % 2, Nat.mod_lt _ (by omega)⟩, ?_⟩⟩
  intro x y hxy
  change G.Adj x.val y.val at hxy
  have H : ∀ (u v : Subtype fun x : V => x ∉ S) (a : V), G.Adj u.val v.val → a ∈ A →
      G.Reachable a u.val → G.dist a u.val < r a → G.Reachable a v.val ∧ G.dist a v.val < r a := by
    intro u v a huv ha hu hd
    obtain ⟨hv, hdv⟩ := ogAdjDists huv hu
    have hn : G.dist a v.val ≠ r a := fun eq => v.property (hsep a ha v.val hv eq)
    exact ⟨hv, by omega⟩
  have hf : f x.val = f y.val := by
    apply ogPickEq
    funext a
    apply propext
    exact ⟨fun ⟨ha, hu, hd⟩ => ⟨ha, H x y a hxy ha hu hd⟩,
      fun ⟨ha, hu, hd⟩ => ⟨ha, H y x a hxy.symm ha hu hd⟩⟩
  obtain ⟨ha, hx, hdx⟩ := (hcover x.val).choose_spec
  change f x.val ∈ A at ha
  change G.Reachable (f x.val) x.val at hx
  change G.dist (f x.val) x.val < r (f x.val) at hdx
  obtain ⟨hy, hdy⟩ := H x y (f x.val) hxy ha hx hdx
  have hb := hbd _ ha
  have hn := hpar hxy hx hy (by omega)
  intro he
  apply hn
  simpa only [← hf] using congrArg Fin.val he

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_160801.main := by
  classical
  refine ⟨921600, ?_⟩
  intro V inst G dec k hk hg hd
  by_cases hsmall : k < 48
  · refine ⟨Finset.univ, ?_, ⟨⟨fun _ => 0, ?_⟩⟩⟩
    · simpa using Nat.mul_le_mul_right (Fintype.card V) (show k ≤ 921600 by omega)
    · intro x
      exact (x.property (Finset.mem_univ _)).elim
  let t := k / 48
  have ht : 0 < t := by omega
  have hkt : k ≤ 96*t := by omega
  obtain ⟨A, hpack, hcover⟩ := ogMaxPack G (6*t)
  let B (a : V) := Finset.univ.filter (fun x => G.Reachable a x ∧ G.dist a x ≤ 3*t)
  let A' := A.filter (fun a => ∃ b, G.Reachable a b ∧ 3*t ≤ G.dist a b)
  have hpB : (↑A' : Set V).PairwiseDisjoint B := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro x hax hbx
    obtain ⟨hax', hax''⟩ := (Finset.mem_filter.mp hax).2
    obtain ⟨hbx', hbx''⟩ := (Finset.mem_filter.mp hbx).2
    have hlt := hpack a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab (hax'.trans hbx'.symm)
    have htri := hax'.dist_triangle_left b
    have he : G.dist x b = G.dist b x := G.dist_comm
    rw [he] at htri
    omega
  have hmass : ∀ a ∈ A', Fintype.card V ≤ 9600 * (B a).card := by
    intro a ha
    obtain ⟨b, hr, hb⟩ := (Finset.mem_filter.mp ha).2
    have h : t * Fintype.card V ≤ (100*k) * (B a).card := ogBallMass G k t hd hr hb
    have h' := h.trans (Nat.mul_le_mul_right (B a).card (show 100*k ≤ t*9600 by omega))
    rw [Nat.mul_assoc] at h'
    exact Nat.le_of_mul_le_mul_left h' ht
  have hcount : A'.card ≤ 9600 := by
    by_cases hn : Fintype.card V = 0
    · have := Finset.card_le_univ A'
      omega
    have hl := Finset.sum_le_sum hmass
    rw [← Finset.mul_sum] at hl
    simp only [Finset.sum_const, nsmul_eq_mul] at hl
    exact Nat.le_of_mul_le_mul_right (hl.trans (Nat.mul_le_mul_left _ (ogSum _ _ hpB))) (by omega)
  choose r hrlo hrhi hthin using fun a : V => ogThin G a t ht
  let L (a : V) := @Finset.filter V (fun x => G.Reachable a x ∧ G.dist a x = r a)
    (fun x => Classical.propDecidable _) Finset.univ
  let S := A'.biUnion L
  have hS : t * S.card ≤ 9600 * Fintype.card V := by
    have h1 : S.card ≤ ∑ a ∈ A', (L a).card := Finset.card_biUnion_le
    have h2 : ∀ a ∈ A', t * (L a).card ≤ Fintype.card V := fun a _ => hthin a
    have h3 := Finset.sum_le_sum h2
    rw [← Finset.mul_sum] at h3
    simp only [Finset.sum_const, nsmul_eq_mul] at h3
    exact ((Nat.mul_le_mul_left t h1).trans h3).trans (Nat.mul_le_mul_right _ hcount)
  refine ⟨S, ?_, ?_⟩
  · calc
      k * S.card ≤ (96*t) * S.card := Nat.mul_le_mul_right _ hkt
      _ = 96 * (t * S.card) := Nat.mul_assoc ..
      _ ≤ 96 * (9600 * Fintype.card V) := Nat.mul_le_mul_left _ hS
      _ = 921600 * Fintype.card V := by rw [← Nat.mul_assoc]
  apply ogColor (A := A) (r := r) (k := k) (hpar := ogParity hg)
  · intro x
    obtain ⟨a, ha, hx, hax⟩ := hcover x
    exact ⟨a, ha, hx, hax.trans_lt (hrlo a)⟩
  · intro a ha
    have := hrhi a
    omega
  · intro a ha x hx he
    have ha' : a ∈ A' := Finset.mem_filter.mpr ⟨ha, x, hx, by have := hrlo a; omega⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha',
      (@Finset.mem_filter V _ (fun x => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, hx, he⟩⟩