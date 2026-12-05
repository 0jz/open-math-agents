import OMAStatements.S_oeis_a157795

open Finset
open scoped BigOperators
open OMA.S_oeis_a157795

namespace OMA

lemma a157795_mem_grid (n a b c : ℕ) :
    (a, b, c) ∈ grid n ↔ a + b + c = n := by
  simp [grid]
  omega

lemma a157795_triangle_subset {n : ℕ} {t : Finset GridPoint}
    (ht : t ∈ upwardTriangles n) : t ⊆ grid n := by
  rcases mem_biUnion.mp ht with ⟨i, hi, ht⟩
  rcases mem_image.mp ht with ⟨⟨a, b, c⟩, hp, rfl⟩
  have hn := mem_range.mp hi
  have he := (a157795_mem_grid _ _ _ _).mp hp
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> rw [a157795_mem_grid] <;> omega

lemma a157795_free_iff {n : ℕ} {s : Finset GridPoint} (hs : s ⊆ grid n) :
    TriangleFree s ↔ ∀ t ∈ upwardTriangles n, ¬ t ⊆ s := by
  constructor
  · intro hf t ht hts
    rcases mem_biUnion.mp ht with ⟨i, hi, ht⟩
    rcases mem_image.mp ht with ⟨⟨a, b, c⟩, hp, rfl⟩
    exact hf a b c (i + 1) (by omega) ⟨hts (by simp), hts (by simp), hts (by simp)⟩
  · intro hf a b c r hr h
    have hn := (a157795_mem_grid _ _ _ _).mp (hs h.1)
    let t : Finset GridPoint := {(a + r, b, c), (a, b + r, c), (a, b, c + r)}
    have ht : t ∈ upwardTriangles n := by
      apply mem_biUnion.mpr
      refine ⟨r - 1, mem_range.mpr (by omega), ?_⟩
      apply mem_image.mpr
      have e : r - 1 + 1 = r := by omega
      refine ⟨(a, b, c), ?_, ?_⟩
      · rw [e, a157795_mem_grid]
        omega
      · simp [e, t]
    apply hf t ht
    intro x hx
    simp only [t, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2

lemma a157795_subsets_sum {α : Type*} [DecidableEq α]
    {G u : Finset α} (hu : u ⊆ G) (B : ℤ) :
    (∑ s ∈ G.powerset.filter (fun s => u ⊆ s), B ^ s.card) =
      B ^ u.card * (1 + B) ^ (G.card - u.card) := by
  have disj (v : Finset α) (hv : v ∈ (G \ u).powerset) : Disjoint u v := by
    rw [Finset.disjoint_left]
    exact fun x hx hxv => (mem_sdiff.mp (mem_powerset.mp hv hxv)).2 hx
  have sub (v : Finset α) (hv : v ∈ (G \ u).powerset) : (u ∪ v) \ u = v := by
    ext x
    have hvx : x ∈ v → x ∉ u := fun h => (mem_sdiff.mp (mem_powerset.mp hv h)).2
    simp only [mem_sdiff, mem_union]
    tauto
  rw [← card_sdiff_of_subset hu, add_comm (1 : ℤ) B,
    ← sum_pow_mul_eq_add_pow B 1 (G \ u)]
  simp only [one_pow, mul_one, mul_sum]
  symm
  apply sum_bij (fun v _ => u ∪ v)
  · intro v hv
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset hu
      (fun _ hx => (mem_sdiff.mp (mem_powerset.mp hv hx)).1)), subset_union_left⟩
  · intro v hv w hw h
    have e := congrArg (fun t : Finset α => t \ u) h
    simpa only [sub v hv, sub w hw] using e
  · intro s hs
    obtain ⟨hsG, hus⟩ := mem_filter.mp hs
    refine ⟨s \ u, mem_powerset.mpr ?_, ?_⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨mem_powerset.mp hsG (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    · ext x
      have h : x ∈ u → x ∈ s := fun hx => hus hx
      simp only [mem_union, mem_sdiff]
      tauto
  · intro v hv
    rw [card_union_of_disjoint (disj v hv), pow_add]

lemma a157795_sieve {α : Type*} [DecidableEq α] (G : Finset α)
    (T : Finset (Finset α)) (hT : ∀ t ∈ T, t ⊆ G) (B : ℤ) :
    (∑ f ∈ T.powerset, (-1 : ℤ) ^ f.card * B ^ (f.biUnion id).card *
      (1 + B) ^ (G.card - (f.biUnion id).card)) =
    ∑ s ∈ G.powerset.filter (fun s => ∀ t ∈ T, ¬ t ⊆ s), B ^ s.card := by
  classical
  calc
    _ = ∑ f ∈ T.powerset, ∑ s ∈ G.powerset,
        if f.biUnion id ⊆ s then (-1 : ℤ) ^ f.card * B ^ s.card else 0 := by
      apply sum_congr rfl
      intro f hf
      have hu : f.biUnion id ⊆ G := by
        intro x hx
        obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
        exact hT t (mem_powerset.mp hf ht) hxt
      rw [← sum_filter, ← mul_sum, a157795_subsets_sum hu, mul_assoc]
    _ = ∑ s ∈ G.powerset, ∑ f ∈ T.powerset,
        if f.biUnion id ⊆ s then (-1 : ℤ) ^ f.card * B ^ s.card else 0 := sum_comm
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro s hs
      let C := T.filter (fun t => t ⊆ s)
      have hC : T.powerset.filter (fun f => f.biUnion id ⊆ s) = C.powerset := by
        ext f
        simp only [mem_filter, mem_powerset, C, Finset.subset_iff, mem_biUnion, id_eq]
        constructor
        · intro h t ht
          exact ⟨h.1 ht, fun x hx => h.2 ⟨t, ht, hx⟩⟩
        · intro h
          exact ⟨fun t ht => (h ht).1, fun x ⟨t, ht, hx⟩ => (h ht).2 hx⟩
      rw [← sum_filter, hC, ← sum_mul]
      by_cases h : ∀ t ∈ T, ¬ t ⊆ s
      · rw [if_pos h]
        have e : C = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro t ht
          exact h t (mem_filter.mp ht).1 (mem_filter.mp ht).2
        simp [e]
      · rw [if_neg h]
        push Not at h
        obtain ⟨t, ht, hts⟩ := h
        have hc : C.Nonempty := ⟨t, mem_filter.mpr ⟨ht, hts⟩⟩
        rw [sum_powerset_neg_one_pow_card_of_nonempty hc, zero_mul]

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a157795.main := by
  classical
  intro n
  let G := grid n
  let T := upwardTriangles n
  let B : ℕ := 2 ^ G.card + 1
  let S := G.powerset.filter (fun s => ∀ t ∈ T, ¬ t ⊆ s)
  have hS (s : Finset GridPoint) : s ∈ S ↔ s ⊆ G ∧ TriangleFree s := by
    simp only [S, mem_filter, mem_powerset]
    exact and_congr_right fun h => (OMA.a157795_free_iff h).symm
  have hn : S.Nonempty := ⟨∅, (hS ∅).mpr ⟨empty_subset _, by simp [TriangleFree]⟩⟩
  obtain ⟨s, hs, hm⟩ := Finset.exists_max_image S Finset.card hn
  let Z : ℕ := ∑ u ∈ S, B ^ u.card
  have hZ : exactValue n = Nat.log B Z := by
    unfold exactValue
    change Nat.log B (∑ f ∈ T.powerset, (-1 : ℤ) ^ f.card * (B : ℤ) ^ (f.biUnion id).card *
      (1 + (B : ℤ)) ^ (G.card - (f.biUnion id).card)).toNat = _
    rw [OMA.a157795_sieve G T (fun _ ht => OMA.a157795_triangle_subset ht)]
    change Nat.log B (∑ u ∈ S, (B : ℤ) ^ u.card).toNat = _
    rw [← show (Z : ℤ) = ∑ u ∈ S, (B : ℤ) ^ u.card by simp [Z]]
    simp
  have hlo : B ^ s.card ≤ Z := Finset.single_le_sum (fun u _ => Nat.zero_le (B ^ u.card)) hs
  have hhi : Z < B ^ (s.card + 1) := by
    have hB : 0 < B := by simp [B]
    have hcard : S.card < B := by
      have hh := card_le_card (filter_subset (fun s => ∀ t ∈ T, ¬ t ⊆ s) G.powerset)
      rw [card_powerset] at hh
      exact Nat.lt_succ_of_le hh
    calc
      Z ≤ ∑ u ∈ S, B ^ s.card := sum_le_sum fun u hu => Nat.pow_le_pow_right hB (hm u hu)
      _ = S.card * B ^ s.card := by simp [sum_const]
      _ < B ^ (s.card + 1) := by
        rw [pow_succ']
        exact Nat.mul_lt_mul_of_pos_right hcard (pow_pos hB _)
  rw [hZ, Nat.log_eq_of_pow_le_of_lt_pow hlo hhi]
  refine ⟨⟨s, ((hS s).mp hs).1, ((hS s).mp hs).2, rfl⟩, ?_⟩
  intro k hk
  rcases hk with ⟨u, hu, hfree, rfl⟩
  exact hm u ((hS u).mpr ⟨hu, hfree⟩)