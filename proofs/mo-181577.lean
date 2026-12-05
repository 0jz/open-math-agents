import OMAStatements.S_mo_181577

open scoped BigOperators
open Finset Polynomial
namespace OMA181577

lemma code_card {F : Type} [Field F] [Fintype F] {n k : ℕ} (a : Fin n → F)
    (ha : Function.Injective a) (hk : k + 1 ≤ n) :
    (OMA.S_mo_181577.RS n k a).ncard = Fintype.card F ^ (k + 1) := by
  let E := degreeLTEquiv F (k + 1)
  let ev (p : degreeLT F (k + 1)) : OMA.S_mo_181577.RS n k a :=
    ⟨fun i => p.val.eval (a i), ⟨p.val, mem_degreeLT.mp p.property, fun _ => rfl⟩⟩
  have hi : Function.Injective ev := by
    intro p q h
    have hb (b : degreeLT F (k + 1)) : b.val.natDegree < n := by
      by_cases h0 : b.val = 0
      · rw [h0, natDegree_zero]
        omega
      have hdeg := mem_degreeLT.mp b.property
      rw [degree_eq_natDegree h0, Nat.cast_lt] at hdeg
      exact hdeg.trans_le hk
    apply Subtype.ext
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ ha
    · intro i
      exact congrFun (congrArg Subtype.val h) i
    · rw [Fintype.card_fin]
      exact max_lt (hb p) (hb q)
  have hs : Function.Surjective ev := by
    intro c
    obtain ⟨p, hp, he⟩ := c.property
    refine ⟨⟨p, mem_degreeLT.mpr hp⟩, Subtype.ext ?_⟩
    exact funext fun i => (he i).symm
  rw [← Nat.card_coe_set_eq, Nat.card_congr ((Equiv.ofBijective ev ⟨hi, hs⟩).symm.trans E.toEquiv),
    Nat.card_eq_fintype_card, Fintype.card_pi_const]

lemma split_card {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β) (h : ∀ x ∈ s, f x ∈ t) :
    s.card = ∑ y ∈ t, (s.filter fun x => f x = y).card := by
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using
    (Finset.sum_fiberwise_of_maps_to h (fun _ : α => (1 : ℕ))).symm

lemma sphere_card {F : Type} [Fintype F] [DecidableEq F] {n : ℕ}
    (x : Fin n → F) (e : ℕ) :
    (univ.filter fun r => hammingDist x r = e).card =
      n.choose e * (Fintype.card F - 1) ^ e := by
  let supp (r : Fin n → F) := univ.filter fun i => x i ≠ r i
  let s := univ.filter fun r => hammingDist x r = e
  change s.card = _
  have hmap : ∀ r ∈ s, supp r ∈ (univ : Finset (Fin n)).powersetCard e := by
    intro r hr
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hr).2⟩
  rw [split_card s _ supp hmap]
  have hf (W : Finset (Fin n)) (hW : W ∈ (univ : Finset (Fin n)).powersetCard e) :
      (s.filter fun r => supp r = W).card = (Fintype.card F - 1) ^ e := by
    have hc := (mem_powersetCard.mp hW).2
    let A (i : Fin n) : Finset F := if i ∈ W then univ.erase (x i) else {x i}
    have hset : s.filter (fun r => supp r = W) = Fintype.piFinset A := by
      ext r
      simp only [s, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      change (supp r).card = e ∧ supp r = W ↔ _
      have hm : supp r = W ↔ ∀ i, r i ∈ A i := by
        rw [Finset.ext_iff]
        apply forall_congr'
        intro i
        by_cases hi : i ∈ W <;> simp [supp, A, hi, eq_comm]
      exact ⟨fun h => hm.mp h.2, fun h => ⟨(congrArg Finset.card (hm.mpr h)).trans hc, hm.mpr h⟩⟩
    rw [hset, Fintype.card_piFinset, ← hc]
    have hA (i : Fin n) : (A i).card = if i ∈ W then Fintype.card F - 1 else 1 := by
      by_cases hi : i ∈ W <;> simp [A, hi, Finset.card_erase_of_mem (mem_univ (x i))]
    simp_rw [hA]
    rw [← Finset.prod_filter]
    simp
  rw [show (∑ W ∈ (univ : Finset (Fin n)).powersetCard e, (s.filter fun r => supp r = W).card) =
      ∑ _W ∈ (univ : Finset (Fin n)).powersetCard e, (Fintype.card F - 1) ^ e from
    Finset.sum_congr rfl hf]
  simp

lemma ball_card {F : Type} [Fintype F] [DecidableEq F] {n : ℕ}
    (x : Fin n → F) (e : ℕ) :
    (univ.filter fun r => hammingDist x r ≤ e).card =
      ∑ i ∈ range (e + 1), n.choose i * (Fintype.card F - 1) ^ i := by
  let s := univ.filter fun r => hammingDist x r ≤ e
  have hm : ∀ r ∈ s, hammingDist x r ∈ range (e + 1) := by
    intro r hr
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hr).2)
  change s.card = _
  rw [split_card s _ (hammingDist x) hm]
  apply sum_congr rfl
  intro i hi
  rw [← sphere_card x i]
  congr 1
  ext r
  simp only [s, mem_filter, mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨h ▸ Nat.le_of_lt_succ (mem_range.mp hi), h⟩⟩

lemma card_indicator {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ((s.filter p).card : ℚ) = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

lemma total_count {α : Type*} [Fintype α] (S : Set α) (R : α → α → Prop)
    [DecidableRel R] (V : ℚ)
    (hv : ∀ c, ((univ.filter (R c)).card : ℚ) = V) :
    (∑ r : α, (Set.ncard {c : α | c ∈ S ∧ R c r} : ℚ)) = (S.ncard : ℚ) * V := by
  let T := (Set.toFinite S).toFinset
  have hT : (↑T : Set α) = S := by simp [T]
  have hr (r : α) : {c : α | c ∈ S ∧ R c r} = ↑(T.filter fun c => R c r) := by
    rw [← hT]
    ext c
    simp
  simp_rw [hr, Set.ncard_coe_finset, card_indicator]
  rw [Finset.sum_comm]
  simp_rw [← card_indicator, hv]
  rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset, hT]

end OMA181577

open OMA181577

theorem OMA.solution : type_of% @OMA.S_mo_181577.main := by
  intro F _ _ _ n k e a ha hk
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hC := congrArg (fun z : ℕ => (z : ℚ)) (code_card a ha hk)
  rw [Nat.cast_pow] at hC
  have hB (x : Fin n → F) := congrArg (fun z : ℕ => (z : ℚ)) (ball_card x e)
  have hS (x : Fin n → F) := congrArg (fun z : ℕ => (z : ℚ)) (sphere_card x e)
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq, Nat.cast_one] at hB hS
  constructor
  · rw [total_count (OMA.S_mo_181577.RS n k a) (fun c r => hammingDist c r ≤ e) _ hB, hC]
  · rw [total_count (OMA.S_mo_181577.RS n k a) (fun c r => hammingDist c r = e) _ hS, hC]