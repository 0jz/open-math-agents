import OMAStatements.S_arxiv_1907_03194

open OMA.S_arxiv_1907_03194
namespace SingerCounter

abbrev V := Fin 7
abbrev R := ZMod 15

def labels : V → R := ![0, 1, 2, 4, 5, 8, 10]

lemma labels_inj : Function.Injective labels := by decide

def red : List (V × V) :=
  [(0,1),(1,0),(0,2),(2,0),(1,2),(2,1),
   (3,4),(4,3),(4,5),(5,4),(5,6),(6,5),(6,3),(3,6)]

lemma red_sym : ∀ p : V × V, p.swap ∈ red ↔ p ∈ red := by decide

lemma red_ne : ∀ p : V × V, p ∈ red → p.1 ≠ p.2 := by decide

def graph : SimpleGraph V where
  Adj x y := x ≠ y ∧ (x,y) ∉ red
  symm := ⟨fun {x y} h => ⟨Ne.symm h.1, fun hm => h.2 ((red_sym (x,y)).mp hm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance graphDec : DecidableRel graph.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (x,y) ∉ red))

lemma graph_conn : graph.Connected := by
  have hh : ∀ w : V, graph.Reachable 0 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.rfl
    · exact (SimpleGraph.Adj.reachable (show graph.Adj 0 3 by decide)).trans
        (SimpleGraph.Adj.reachable (show graph.Adj 3 1 by decide))
    · exact (SimpleGraph.Adj.reachable (show graph.Adj 0 3 by decide)).trans
        (SimpleGraph.Adj.reachable (show graph.Adj 3 2 by decide))
    all_goals exact SimpleGraph.Adj.reachable (by decide)
  exact SimpleGraph.Connected.mk (fun i j => (hh i).symm.trans (hh j))

lemma graph_reg_comp : graph.IsRegularOfDegree 4 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  fin_cases v <;> decide

lemma graph_reg [d : DecidableRel graph.Adj] : graph.IsRegularOfDegree 4 := by
  have he : d = graphDec := Subsingleton.elim _ _
  subst d
  exact graph_reg_comp

def diff (l : V → V) (p : V × V) : R := labels (l p.1) - labels (l p.2)

def ofList (s : List V) (j : V) : V := s.getD j.val 0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
lemma finite_check :
    ((List.finRange 7).permutations'.all
      (fun s => !(decide (red.map (diff (ofList s))).Nodup))) = true := by
  rfl

lemma no_rainbow (l : V ≃ V) : ¬ (red.map (diff l)).Nodup := by
  let s := (List.finRange 7).map l
  have hs : s ∈ (List.finRange 7).permutations' := by
    apply List.mem_permutations'.mpr
    have h1 : s.Nodup := (List.nodup_finRange 7).map l.injective
    apply (List.perm_ext_iff_of_nodup h1 (List.nodup_finRange 7)).mpr
    intro a
    refine ⟨fun _ => List.mem_finRange _, fun _ => List.mem_map.mpr ?_⟩
    exact ⟨l.symm a, List.mem_finRange _, l.apply_symm_apply a⟩
  have hl : ofList s = l := by
    funext j
    fin_cases j <;> rfl
  have ht := List.all_eq_true.mp finite_check s hs
  simpa [hl] using ht

lemma total_base : ∀ a : R, a ≠ 0 →
    (Finset.univ.filter (fun p => diff id p = a)).card = 3 := by decide

lemma total_count (l : V ≃ V) (a : R) (ha : a ≠ 0) :
    (Finset.univ.filter (fun p => diff l p = a)).card = 3 := by
  rw [← total_base a ha]
  apply Finset.card_bij (fun p _ => (l p.1, l p.2))
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  · intro p hp q hq e
    exact Prod.ext (l.injective (congrArg Prod.fst e)) (l.injective (congrArg Prod.snd e))
  · intro p hp
    refine ⟨(l.symm p.1, l.symm p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    simpa [diff] using (Finset.mem_filter.mp hp).2

lemma counts_impossible (l : V ≃ V) (h : ∀ a : R, a ≠ 0 →
    (Finset.univ.filter (fun p => graph.Adj p.1 p.2 ∧ diff l p = a)).card = 2) : False := by
  apply no_rainbow l
  apply (List.nodup_map_iff_inj_on (show red.Nodup by decide)).mpr
  intro p hp r hr he
  by_contra hne
  have ha : diff l p ≠ 0 := sub_ne_zero.mpr (fun h => red_ne p hp (l.injective (labels_inj h)))
  let S := Finset.univ.filter (fun w : V × V => graph.Adj w.1 w.2 ∧ diff l w = diff l p)
  have hc : S.card = 2 := h _ ha
  have hpS : p ∉ S := fun h => (Finset.mem_filter.mp h).2.1.2 hp
  have hrS : r ∉ S := fun h => (Finset.mem_filter.mp h).2.1.2 hr
  have hpRS : p ∉ insert r S := by simpa [hne] using hpS
  have ht : (insert p (insert r S)) ⊆ Finset.univ.filter (fun w => diff l w = diff l p) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rfl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact he.symm
    · exact (Finset.mem_filter.mp hw).2.2
  have hh := Finset.card_le_card ht
  rw [Finset.card_insert_of_notMem hpRS, Finset.card_insert_of_notMem hrS, hc, total_count l _ ha] at hh
  omega

lemma char_two {F K : Type} [Field F] [Field K] [Algebra F K] (hF : Nat.card F = 2) : (2 : K) = 0 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [hF]; decide)
  let := Fintype.ofFinite F
  have hc : Fintype.card F = 2 := by rwa [← Nat.card_eq_fintype_card]
  have h0 := FiniteField.cast_card_eq_zero F
  have h1 := congrArg (algebraMap F K) h0
  rw [map_natCast, map_zero, hc] at h1
  exact h1

lemma root_cases {K : Type} [Field K] {g : K} (h : IsPrimitiveRoot g 15) (h2 : (2 : K) = 0) :
    g ^ 4 = g + 1 ∨ (g⁻¹) ^ 4 = g⁻¹ + 1 := by
  have hp := h.pow_eq_one
  have h3 : g ^ 3 ≠ 1 := fun he => (by decide : ¬ 15 ∣ 3) (h.dvd_of_pow_eq_one 3 he)
  have h5 : g ^ 5 ≠ 1 := fun he => (by decide : ¬ 15 ∣ 5) (h.dvd_of_pow_eq_one 5 he)
  have hg : g ≠ 0 := fun h0 => by simp [h0] at hp
  have hf : (g ^ 4 - g - 1) * (g ^ 4 - g ^ 3 - 1) * (g ^ 3 - 1) * (g ^ 5 - 1) = 0 := by
    have hfac : (g ^ 4 - g - 1) * (g ^ 4 - g ^ 3 - 1) * (g ^ 3 - 1) * (g ^ 5 - 1) =
        (g ^ 15 - 1) * (g - 1) + 2 * (g - g ^ 4 - g ^ 5 - g ^ 6 + g ^ 8 + g ^ 9 + g ^ 10 - g ^ 13) := by
      ring
    rw [hfac, hp, h2]
    simp
  have hm : (g ^ 4 - g - 1) * (g ^ 4 - g ^ 3 - 1) = 0 := by
    rcases mul_eq_zero.mp hf with h' | h'
    · exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr h3)
    · exact (h5 (sub_eq_zero.mp h')).elim
  rcases mul_eq_zero.mp hm with h' | h'
  · left
    linear_combination h'
  · right
    apply (mul_right_inj' (pow_ne_zero 4 hg)).mp
    rw [mul_add, ← mul_pow, mul_inv_cancel₀ hg, one_pow, mul_one]
    have he : g ^ 4 * g⁻¹ = g ^ 3 := by
      rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, mul_assoc, mul_inv_cancel₀ hg, mul_one]
    rw [he]
    have h4 : g ^ 4 = g ^ 3 + 1 := by linear_combination h'
    rw [h4]
    linear_combination -g ^ 3 * h2

lemma triple {F K : Type} [Field F] [Field K] [Algebra F K] (H : Submodule F K)
    (hF : Nat.card F = 2) (hK : Nat.card K = 16) (hH : Module.finrank F H = 3) (g : K) :
    ∃ x : K, x ≠ 0 ∧ x ∈ H ∧ x * g ∈ H ∧ x * g ^ 2 ∈ H := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; decide)
  have : Module.Finite F K := Module.Finite.of_finite
  have hd : Module.finrank F K = 4 := by
    have he := Module.natCard_eq_pow_finrank (K := F) (V := K)
    rw [hF, hK] at he
    exact pow_right_injective₀ (by decide : 0 < (2 : ℕ)) (by decide : (2 : ℕ) ≠ 1)
      (he.symm.trans (by decide : 16 = 2 ^ 4))
  have hqd : Module.finrank F (K ⧸ H) = 1 := by
    have h := Submodule.finrank_quotient_add_finrank H
    omega
  have hq : Nat.card (K ⧸ H) = 2 := by
    rw [Module.natCard_eq_pow_finrank (K := F), hF, hqd, pow_one]
  have : Finite (K ⧸ H) := Nat.finite_of_card_ne_zero (by rw [hq]; decide)
  let f : K → (K ⧸ H) × (K ⧸ H) × (K ⧸ H) :=
    fun x => (H.mkQ x, H.mkQ (x * g), H.mkQ (x * g ^ 2))
  have hf : ¬ Function.Injective f := by
    intro hf
    have hc := Nat.card_le_card_of_injective f hf
    rw [hK, Nat.card_prod, Nat.card_prod, hq] at hc
    omega
  obtain ⟨x,y,hxy,hn⟩ := Function.not_injective_iff.mp hf
  refine ⟨x-y, sub_ne_zero.mpr hn, ?_, ?_, ?_⟩
  · rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
    exact sub_eq_zero.mpr (congrArg Prod.fst hxy)
  · rw [sub_mul, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
    exact sub_eq_zero.mpr (congrArg (fun z => z.2.1) hxy)
  · rw [sub_mul, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
    exact sub_eq_zero.mpr (congrArg (fun z => z.2.2) hxy)

def powZ {K : Type} [Field K] (g : K) (a : R) : K := g ^ a.val

lemma powZ_add {K : Type} [Field K] {g : K} (hg : g ^ 15 = 1) (a b : R) :
    powZ g (a+b) = powZ g a * powZ g b := by
  have he (n : ℕ) : g ^ n = g ^ (n % 15) := calc
    _ = g ^ (n % 15 + 15 * (n / 15)) := congrArg (fun k : ℕ => g ^ k) (Nat.mod_add_div n 15).symm
    _ = _ := by rw [pow_add, pow_mul, hg, one_pow, mul_one]
  simp only [powZ, ZMod.val_add, ← he, pow_add]

lemma powZ_neg {K : Type} [Field K] {g : K} (hg : g ^ 15 = 1) (a : R) :
    powZ g (-a) = powZ (g⁻¹) a := by
  have he := powZ_add hg (-a) a
  rw [neg_add_cancel] at he
  have hz : powZ g 0 = 1 := by simp [powZ]
  rw [hz] at he
  change powZ g (-a) = g⁻¹ ^ a.val
  rw [inv_pow]
  exact eq_inv_of_mul_eq_one_left he.symm

lemma shift_into {F K : Type} [Field F] [Field K] [Algebra F K] (H : Submodule F K)
    (hF : Nat.card F = 2) (hK : Nat.card K = 16) (hH : Module.finrank F H = 3)
    {g : K} (hg : IsPrimitiveRoot g 15) (h4 : g ^ 4 = g + 1) :
    ∃ t : R, ∀ j : V, powZ g (t + labels j) ∈ H := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; decide)
  let := Fintype.ofFinite K
  obtain ⟨x,hx,h0,h1,h2⟩ := triple H hF hK hH g
  have hc : Fintype.card K = 16 := by rwa [← Nat.card_eq_fintype_card]
  have hx15 : x ^ 15 = 1 := by
    have he := FiniteField.pow_card_sub_one_eq_one x hx
    rwa [hc] at he
  obtain ⟨n,hn,hgn⟩ := hg.eq_pow_of_pow_eq_one hx15
  refine ⟨(n : R), ?_⟩
  intro j
  rw [powZ_add hg.pow_eq_one]
  have hnx : powZ g (n : R) = x := by
    rwa [powZ, ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  rw [hnx]
  have h5 : g ^ 5 = g ^ 2 + g := by
    calc
      _ = g ^ 4 * g := by ring
      _ = _ := by rw [h4]; ring
  have hc := char_two (K := K) hF
  have h8 : g ^ 8 = g ^ 2 + 1 := by
    calc
      _ = (g ^ 4) ^ 2 := by ring
      _ = _ := by rw [h4]; linear_combination g * hc
  have h10 : g ^ 10 = g ^ 2 + g + 1 := by
    calc
      _ = (g ^ 5) ^ 2 := by ring
      _ = _ := by rw [h5]; linear_combination h4 + g ^ 3 * hc
  fin_cases j
  · change x * g ^ 0 ∈ H
    simpa using h0
  · change x * g ^ 1 ∈ H
    simpa using h1
  · exact h2
  · change x * g ^ 4 ∈ H
    simpa [h4, mul_add] using H.add_mem h1 h0
  · change x * g ^ 5 ∈ H
    simpa [h5, mul_add] using H.add_mem h2 h1
  · change x * g ^ 8 ∈ H
    simpa [h8, mul_add] using H.add_mem h2 h0
  · change x * g ^ 10 ∈ H
    simpa [h10, mul_add] using H.add_mem (H.add_mem h2 h1) h0

lemma affine {D : Set R} (h : IsSingerDifferenceSet 2 4 D) :
    ∃ (u : R ≃+ R) (t : R), ∀ j : V, t + u (labels j) ∈ D := by
  rcases h with ⟨F,K,fF,fK,A,g,H,hF,hK,hg,hH,hD⟩
  let : Field F := fF
  let : Field K := fK
  let : Algebra F K := A
  change Nat.card K = 16 at hK
  change IsPrimitiveRoot g 15 at hg
  change Module.finrank F H = 3 at hH
  rcases root_cases hg (char_two (K := K) hF) with h4 | h4
  · obtain ⟨t,ht⟩ := shift_into H hF hK hH hg h4
    refine ⟨AddEquiv.refl R, t, ?_⟩
    intro j
    rw [hD]
    exact ht j
  · obtain ⟨t,ht⟩ := shift_into H hF hK hH hg.inv h4
    refine ⟨AddEquiv.neg R, -t, ?_⟩
    intro j
    rw [hD]
    change powZ g (-t + -labels j) ∈ H
    rw [← neg_add, powZ_neg hg.pow_eq_one]
    exact ht j

lemma not_graceful : ¬ SingerGraceful 2 4 2 graph := by
  classical
  rintro ⟨D,f,hD,hf⟩
  change Set R at D
  change V ≃ ↥D at f
  obtain ⟨u,t,hu⟩ := affine hD
  let e : V → D := fun j => ⟨t + u (labels j), hu j⟩
  have he : Function.Injective e := by
    intro x y h
    exact labels_inj (u.injective (add_left_cancel (congrArg Subtype.val h)))
  let E : V ≃ D := Equiv.ofBijective e (he.bijective_of_nat_card_le (Nat.card_congr f).ge)
  let l := f.trans E.symm
  have hl (x : V) : (f x).val = t + u (labels (l x)) := by
    exact (congrArg Subtype.val (E.apply_symm_apply (f x))).symm
  apply counts_impossible l
  intro a ha
  have hua : u a ≠ 0 := by simpa using (u.injective.ne ha : u a ≠ u 0)
  have hcount := hf (u a) hua
  let P : V × V → Prop := fun p => graph.Adj p.1 p.2 ∧ diff l p = a
  let Q : V × V → Prop := fun p => graph.Adj p.1 p.2 ∧ (f p.1).val - (f p.2).val = u a
  have same : Finset.univ.filter P = Finset.univ.filter Q := by
    apply Finset.ext
    intro p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Q]
    rw [hl, hl, add_sub_add_left_eq_sub, ← map_sub, u.injective.eq_iff]
    rfl
  change (Finset.univ.filter P).card = 2
  rw [same]
  let dQ : DecidablePred Q := fun p =>
    @instDecidableAnd _ _ (Classical.propDecidable (graph.Adj p.1 p.2))
      (ZMod.decidableEq (qNumber 2 4) ((f p.1).val - (f p.2).val) (u a))
  have hc' : (@Finset.filter (V × V) Q dQ Finset.univ).card = 2 := hcount
  refine Eq.trans (congrArg Finset.card ?_) hc'
  exact congrArg (fun d : DecidablePred Q => @Finset.filter (V × V) Q d Finset.univ)
    (Subsingleton.elim _ _)

end SingerCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1907_03194.main) := by
  intro h
  exact SingerCounter.not_graceful (h 2 4 2 Nat.prime_two.isPrimePow (by decide) (by decide)
    (by decide) SingerCounter.graph SingerCounter.graph_conn
    (@SingerCounter.graph_reg (fun _ _ => Classical.propDecidable _)))
