import OMAStatements.S_mo_150524

open Finset Filter
open scoped BigOperators Topology
namespace OMA.S_mo_150524

abbrev Draw (n M : ℕ) := (Fin n → Fin M) × Finset (Fin n)

def value {n M : ℕ} (a : Draw n M) (i : Fin n) : ℤ :=
  (a.1 i).val + ((if i ∈ a.2 then (M : ℤ) else 0) - M)

lemma digit_bounds {M : ℕ} (x : Fin M) : 0 ≤ (x.val : ℤ) ∧ (x.val : ℤ) < M := by
  exact ⟨by positivity, by exact_mod_cast x.isLt⟩

lemma point_components {n M : ℕ} {a c : Draw n M} {i : Fin n} (H : value a i = value c i) :
    a.1 i = c.1 i ∧ (i ∈ a.2 ↔ i ∈ c.2) := by
  have hd := digit_bounds (a.1 i)
  have he := digit_bounds (c.1 i)
  unfold value at H
  by_cases ha : i ∈ a.2 <;> by_cases hc : i ∈ c.2 <;> simp [ha, hc] at H ⊢
  · exact Fin.ext (by omega)
  · omega
  · omega
  · exact Fin.ext (by omega)

lemma value_inj {n M : ℕ} : Function.Injective (@value n M) := by
  intro a c h
  apply Prod.ext
  · funext i
    exact (point_components (congrFun h i)).1
  · exact Finset.ext fun i => (point_components (congrFun h i)).2

lemma card_fixed {n M : ℕ} (j : Fin n) (z : Fin M) :
    ((univ : Finset (Fin n → Fin M)).filter fun f => f j = z).card = M ^ (n - 1) := by
  classical
  let S : Fin n → Finset (Fin M) := fun i => if i = j then {z} else univ
  have hS : ((univ : Finset (Fin n → Fin M)).filter fun f => f j = z) = Fintype.piFinset S := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i = j
      · subst i; simp [S, h]
      · simp [S, hi]
    · intro h
      simpa [S] using h j
  rw [hS, Fintype.card_piFinset]
  calc
    (∏ i : Fin n, (S i).card) = ∏ i ∈ univ.erase j, (S i).card := by
      rw [← Finset.prod_erase_mul _ _ (mem_univ j)]
      simp [S]
    _ = M ^ (n - 1) := by
      rw [Finset.prod_congr rfl (g := fun _ => M)]
      · simp
      · intro i hi; simp [S, (mem_erase.mp hi).1]

lemma sum_value {n M : ℕ} (s : Finset (Fin n)) (a : Draw n M) :
    ∑ i ∈ s, value a i = (∑ i ∈ s, ((a.1 i).val : ℤ)) + (M : ℤ) * (a.2 ∩ s).card - (M : ℤ) * s.card := by
  classical
  unfold value
  rw [sum_add_distrib, sum_sub_distrib, sum_ite]
  rw [Finset.inter_comm a.2 s, ← Finset.filter_mem_eq_inter]
  simp [mul_comm, add_sub_assoc]

lemma digit_count_unique {M x y k l : ℤ} (hx : 0 ≤ x) (hx' : x < M)
    (hy : 0 ≤ y) (hy' : y < M) (h : x + M*k = y + M*l) : x = y ∧ k = l := by
  have hM : 0 < M := by omega
  have hk : k = l := by
    rcases lt_trichotomy k l with t | t | t
    · have H := mul_le_mul_of_nonneg_left (show k+1 ≤ l by omega) hM.le
      linarith
    · exact t
    · have H := mul_le_mul_of_nonneg_left (show l+1 ≤ k by omega) hM.le
      linarith
  subst l
  exact ⟨by omega, rfl⟩

lemma solution_count {n M : ℕ} (hM : 0 < M) (s t : Finset (Fin n)) (ht : t ⊆ s)
    (j : Fin n) (hj : j ∈ s) (b : ℤ) (C : ℕ) (hC : ∀ k, t.card.choose k ≤ C) :
    ((univ : Finset (Draw n M)).filter fun a => ∑ i ∈ s, value a i = b).card ≤
      C * (M^(n-1) * 2^(n-t.card)) := by
  classical
  let z : Fin M := ⟨0, hM⟩
  let A := (univ : Finset (Draw n M)).filter fun a => ∑ i ∈ s, value a i = b
  let f : Draw n M → Draw n M := fun a => (Function.update a.1 j z, a.2 \ t)
  let B := ((univ : Finset (Fin n → Fin M)).filter fun d => d j = z).product ((univ \ t).powerset)
  have hcB : B.card = M^(n-1) * 2^(n-t.card) := by
    simp [B, card_fixed, card_sdiff_of_subset (subset_univ t)]
  rw [← hcB]
  apply card_le_mul_card_image_of_maps_to (f := f) (t := B)
  · intro a ha
    have H : a.2 \ t ⊆ univ \ t := by
      intro i hi
      exact Finset.mem_sdiff.mpr ⟨mem_univ _, (Finset.mem_sdiff.mp hi).2⟩
    simp [B, f, H]
  · intro y hy
    let F := A.filter fun a => f a = y
    change F.card ≤ C
    have same (a c : Draw n M) (ha : a ∈ F) (hc : c ∈ F) : a.1 = c.1 ∧ (a.2 ∩ t).card = (c.2 ∩ t).card := by
      have h := (mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm
      have hd (i : Fin n) (hi : i ≠ j) : a.1 i = c.1 i := by
        have H := congrFun (congrArg Prod.fst h) i
        simpa [f, Function.update_of_ne hi] using H
      have hsuma := (mem_filter.mp (mem_filter.mp ha).1).2
      have hsumc := (mem_filter.mp (mem_filter.mp hc).1).2
      rw [sum_value, ← sum_erase_add _ _ hj] at hsuma hsumc
      have hsum : (∑ i ∈ s.erase j, ((a.1 i).val : ℤ)) = ∑ i ∈ s.erase j, ((c.1 i).val : ℤ) := by
        apply sum_congr rfl
        intro i hi
        rw [hd i (mem_erase.mp hi).1]
      have hdc := digit_count_unique (k := ((a.2 ∩ s).card : ℤ)) (l := ((c.2 ∩ s).card : ℤ))
        (digit_bounds (a.1 j)).1 (digit_bounds (a.1 j)).2
        (digit_bounds (c.1 j)).1 (digit_bounds (c.1 j)).2 (by linarith)
      have Hcard (d : Draw n M) : ((d.2 \ t) ∩ s).card + (d.2 ∩ t).card = (d.2 ∩ s).card := by
        have hsub : d.2 ∩ t ⊆ d.2 ∩ s := by
          intro i hi
          exact mem_inter.mpr ⟨(mem_inter.mp hi).1, ht (mem_inter.mp hi).2⟩
        have heq : (d.2 ∩ s) \ (d.2 ∩ t) = (d.2 \ t) ∩ s := by
          ext i
          simp only [Finset.mem_sdiff, mem_inter]
          tauto
        rw [← heq, card_sdiff_add_card_eq_card hsub]
      refine ⟨funext fun i => ?_, ?_⟩
      · by_cases hi : i = j
        · subst i; exact Fin.ext (by exact_mod_cast hdc.1)
        · exact hd i hi
      · have hh := congrArg Prod.snd h
        change a.2 \ t = c.2 \ t at hh
        have hcard := Hcard a
        rw [hh] at hcard
        have hk : (a.2 ∩ s).card = (c.2 ∩ s).card := by exact_mod_cast hdc.2
        have hcc := Hcard c
        omega
    by_cases hF : F.Nonempty
    · obtain ⟨a, ha⟩ := hF
      apply le_trans _ (hC ((a.2 ∩ t).card))
      rw [← card_powersetCard]
      apply card_le_card_of_injOn (fun c : Draw n M => c.2 ∩ t)
      · intro c hc
        exact mem_powersetCard.mpr ⟨inter_subset_right, (same c a hc ha).2⟩
      · intro c hc d hd he
        change c.2 ∩ t = d.2 ∩ t at he
        have h := (mem_filter.mp hc).2.trans (mem_filter.mp hd).2.symm
        have hh := congrArg Prod.snd h
        change c.2 \ t = d.2 \ t at hh
        apply Prod.ext (same c d hc hd).1
        calc
          c.2 = (c.2 \ t) ∪ (c.2 ∩ t) := by ext i; simp only [mem_union, Finset.mem_sdiff, mem_inter]; tauto
          _ = (d.2 \ t) ∪ (d.2 ∩ t) := by rw [hh, he]
          _ = d.2 := by ext i; simp only [mem_union, Finset.mem_sdiff, mem_inter]; tauto
    · simp [not_nonempty_iff_eq_empty.mp hF]

lemma card_bounded_union {α β : Type*} [DecidableEq β] (S : Finset α) (E : α → Finset β)
    (C : ℕ) (h : ∀ i ∈ S, (E i).card ≤ C) : (S.biUnion E).card ≤ S.card * C := by
  calc
    _ ≤ ∑ i ∈ S, (E i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ S, C := sum_le_sum h
    _ = _ := by simp

lemma forced_count {n M : ℕ} (hM : 0 < M) (j : Fin n) (A : Finset (Draw n M))
    (hc : ∀ a ∈ A, ∀ c ∈ A, (∀ k, k ≠ j → value a k = value c k) → value a j = value c j) :
    A.card ≤ M^(n-1)*2^n := by
  classical
  let z : Fin M := ⟨0, hM⟩
  let B : Finset (Draw n M) := ((univ : Finset (Fin n → Fin M)).filter fun f => f j = z).product univ
  have hB : B.card = M^(n-1)*2^n := by simp [B, card_fixed]
  rw [← hB]
  let f : Draw n M → Draw n M := fun a => (Function.update a.1 j z, a.2)
  apply card_le_card_of_injOn f
  · intro a ha
    simp [B, f]
  · intro a ha c hcc h
    have he (k : Fin n) (hk : k ≠ j) : value a k = value c k := by
      have hd := congrFun (congrArg Prod.fst h) k
      have hb := congrArg Prod.snd h
      change a.2 = c.2 at hb
      change Function.update a.1 j z k = Function.update c.1 j z k at hd
      rw [Function.update_of_ne hk, Function.update_of_ne hk] at hd
      simp [value, hd, hb]
    apply value_inj
    funext k
    by_cases hk : k = j
    · subst k; exact hc a ha c hcc he
    · exact he k hk

def valid {n M : ℕ} (a : Draw n M) : Prop :=
  Function.Injective (value a) ∧ ∀ i, value a i ≠ -(M : ℤ)

noncomputable def validDraws (n : ℕ) : Finset (Draw n (2^n)) := by
  classical
  exact univ.filter valid

noncomputable def invalidDraws (n : ℕ) : Finset (Draw n (2^n)) := by
  classical
  exact univ.filter fun a => ¬ valid a

lemma invalid_count (n : ℕ) : (invalidDraws n).card ≤
      (n * (n+1)) * ((2^n)^(n-1)*2^n) := by
  classical
  let M : ℕ := 2^n
  let S : Finset (Fin n × Option (Fin n)) := univ
  let E : Fin n × Option (Fin n) → Finset (Draw n M) := fun p => univ.filter fun a =>
    match p.2 with
    | none => value a p.1 = -(M : ℤ)
    | some k => p.1 ≠ k ∧ value a p.1 = value a k
  calc
    _ ≤ (S.biUnion E).card := by
      apply card_le_card
      intro a ha
      have h := (mem_filter.mp ha).2
      simp only [valid, not_and_or, Function.Injective, not_forall, not_ne_iff] at h
      rcases h with ⟨j, k, h⟩ | ⟨j, hj⟩
      · refine mem_biUnion.mpr ⟨(j, some k), mem_univ _, ?_⟩
        simp only [E, mem_filter, mem_univ, true_and]
        exact ⟨h.2, h.1⟩
      · refine mem_biUnion.mpr ⟨(j, none), mem_univ _, ?_⟩
        simp only [E, mem_filter, mem_univ, true_and]
        exact hj
    _ ≤ S.card * (M^(n-1)*2^n) := by
      apply card_bounded_union
      rintro ⟨j, p⟩ hp
      apply forced_count (by positivity) j
      intro a ha c hc he
      have ha' := (mem_filter.mp ha).2
      have hc' := (mem_filter.mp hc).2
      cases p with
      | none => exact ha'.trans hc'.symm
      | some k => exact ha'.2.trans ((he k ha'.1.symm).trans hc'.2.symm)
    _ = _ := by simp [S, M]

def anyHit {n : ℕ} (a : Fin n → ℤ) (b : ℤ) : Prop :=
  ∃ s : Finset (Fin n), s.Nonempty ∧ ∑ i ∈ s, a i = b

noncomputable def encodedHits (n : ℕ) (b : ℤ) : Finset (Draw n (2^n)) := by
  classical
  exact univ.filter fun a => anyHit (value a) b

lemma small_sets {n K : ℕ} : ((univ : Finset (Finset (Fin n))).filter (fun s => s.card < K)).card ≤ K * (n+1)^K := by
  classical
  calc
    _ ≤ (n+1)^K * (range K).card := by
      apply Finset.card_le_mul_card_image_of_maps_to (f := Finset.card) (t := range K)
      · intro s hs
        simpa using (mem_filter.mp hs).2
      · intro k hk
        have hkk := mem_range.mp hk
        have hsub : ((univ : Finset (Finset (Fin n))).filter (fun s => s.card < K)).filter (fun s => s.card = k) ⊆ powersetCard k univ := by
          intro s hs
          exact mem_powersetCard_univ.mpr (mem_filter.mp hs).2
        exact (card_le_card hsub).trans (by
          simp only [card_powersetCard, card_univ, Fintype.card_fin]
          calc
            n.choose k ≤ n^k := Nat.choose_le_pow n k
            _ ≤ (n+1)^k := Nat.pow_le_pow_left (by omega) _
            _ ≤ (n+1)^K := Nat.pow_le_pow_right (by omega) hkk.le)
    _ = _ := by rw [card_range, mul_comm]

lemma hit_count (n m : ℕ) (b : ℤ) : (encodedHits n b).card ≤
    (2*m*(n+1)^(2*m))*((2^n)^(n-1)*2^n) + 2^n*(m.centralBinom*((2^n)^(n-1)*2^(n-2*m))) := by
  classical
  let S : Finset (Finset (Fin n)) := univ.filter fun s => s.Nonempty ∧ s.card < 2*m
  let T : Finset (Finset (Fin n)) := univ.filter fun s => s.Nonempty ∧ 2*m ≤ s.card
  let E (s : Finset (Fin n)) : Finset (Draw n (2^n)) := univ.filter fun a => ∑ i ∈ s, value a i = b
  have hS : S.card ≤ 2*m*(n+1)^(2*m) := by
    apply le_trans _ small_sets
    apply card_le_card
    intro s hs
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.2⟩
  have hT : T.card ≤ 2^n := by
    simpa using (card_le_card (subset_univ T))
  have hs : (S.biUnion E).card ≤ (2*m*(n+1)^(2*m))*((2^n)^(n-1)*2^n) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hS)
    apply card_bounded_union
    intro s hs
    obtain ⟨j, hj⟩ := (mem_filter.mp hs).2.1
    simpa using solution_count (M := 2^n) (by positivity) s ∅ (empty_subset _) j hj b 1 (by
      intro k
      simpa using Nat.choose_le_pow 0 k |>.trans (Nat.pow_le_pow_left (by omega : 0 ≤ 1) k) )
  have ht : (T.biUnion E).card ≤ 2^n*(m.centralBinom*((2^n)^(n-1)*2^(n-2*m))) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hT)
    apply card_bounded_union
    intro s hs
    obtain ⟨hN, hK⟩ := (mem_filter.mp hs).2
    obtain ⟨j, hj⟩ := hN
    obtain ⟨t, hts, htc⟩ := exists_subset_card_eq hK
    have H := solution_count (M := 2^n) (by positivity) s t hts j hj b m.centralBinom
      (by rw [htc]; exact fun k => Nat.choose_le_centralBinom k m)
    simpa [htc] using H
  calc
    _ ≤ ((S.biUnion E) ∪ (T.biUnion E)).card := by
      apply card_le_card
      intro a ha
      obtain ⟨s, hs, he⟩ := (mem_filter.mp ha).2
      have hE : a ∈ E s := mem_filter.mpr ⟨mem_univ _, he⟩
      rcases lt_or_ge s.card (2*m) with h | h
      · exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, hs, h⟩, hE⟩))
      · exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, hs, h⟩, hE⟩))
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add hs ht

lemma polynomial_decay (K : ℕ) : Tendsto (fun n : ℕ => ((n : ℝ) + 1)^K / 2^n) atTop (𝓝 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt K (show (1 : ℝ) < 2 by norm_num)
  have H := (h.comp (tendsto_add_atTop_nat 1)).const_mul (2 : ℝ)
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ, mul_zero] at H
  convert H using 1
  funext n
  ring

lemma sup_binom (m : ℕ) : ((m : ℝ)+1) * ((m.centralBinom : ℝ) / 4^m)^2 ≤ 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    let r : ℝ := (m.centralBinom : ℝ) / 4^m
    have hrec : ((m+1).centralBinom : ℝ) / 4^(m+1) = r * ((2*(m : ℝ)+1)/(2*m+2)) := by
      have h := Nat.succ_mul_centralBinom_succ m
      have h' : ((m : ℝ)+1) * ((m+1).centralBinom : ℝ) = 2 * (2*m+1) * (m.centralBinom : ℝ) := by
        exact_mod_cast h
      dsimp [r]
      rw [pow_succ]
      have hn : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      field_simp
      linear_combination 2 * h'
    have coeff : ((m : ℝ)+2) * (((2*(m : ℝ)+1)/(2*m+2))^2) ≤ m+1 := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ m by positivity]
    have H := mul_le_mul_of_nonneg_right coeff (sq_nonneg r)
    simp only [Nat.cast_succ]
    rw [hrec, mul_pow]
    calc
      _ = ((m : ℝ)+2) * (((2*(m : ℝ)+1)/(2*m+2))^2) * r^2 := by ring
      _ ≤ _ := H.trans ih

lemma central_small (δ : ℝ) (hδ : 0 < δ) : ∃ m : ℕ, (m.centralBinom : ℝ) / 4^m < δ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ^2)
  refine ⟨m, ?_⟩
  by_contra! H
  have hsq := (pow_le_pow_left₀ hδ.le H 2)
  have h := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ (m : ℝ)+1 by positivity)
  have hh := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hm
  nlinarith [h.trans (sup_binom m), sq_nonneg δ]

lemma final_arithmetic (n m : ℕ) (ε : ℝ) (hε : 0 < ε) (hb : 0 < n)
    (A B S X Y : ℕ) (hpart : A + B = S) (hS : S + X = (2^n)^n * 2^n)
    (hX : X ≤ (n*(n+1))*((2^n)^(n-1)*2^n)) (hB : B ≤ Y)
    (hY : Y ≤ (2*m*(n+1)^(2*m))*((2^n)^(n-1)*2^n) + 2^n*(m.centralBinom*((2^n)^(n-1)*2^(n-2*m))))
    (hmn : 2*m ≤ n)
    (hδ : (m.centralBinom : ℝ) / 4^m < ε/4)
    (hs : ((2*m : ℕ) : ℝ) * (((n : ℝ)+1)^(2*m)/2^n) < ε/4)
    (hx : (((n : ℝ)+1)^2/2^n) < 1/2) : 1 - ε < (A : ℝ) / (S : ℝ) := by
  let D : ℝ := ((2 : ℝ)^n)^n * 2^n
  have hD : 0 < D := by positivity
  have hpart' : (A : ℝ) + B = S := by exact_mod_cast hpart
  have hS' : (S : ℝ) + X = D := by unfold D; exact_mod_cast hS
  have hX' : (X : ℝ) ≤ (n*(n+1))*(((2 : ℝ)^n)^(n-1)*2^n) := by exact_mod_cast hX
  have hB' : (B : ℝ) ≤ Y := by exact_mod_cast hB
  have hY' : (Y : ℝ) ≤ ((2*m : ℕ) : ℝ)*((n : ℝ)+1)^(2*m)*(((2 : ℝ)^n)^(n-1)*2^n) + 2^n*((m.centralBinom : ℝ)*(((2 : ℝ)^n)^(n-1)*2^(n-2*m))) := by exact_mod_cast hY
  have hpow : ((2 : ℝ)^n)^n = ((2 : ℝ)^n)^(n-1)*2^n := by
    calc
      _ = ((2 : ℝ)^n)^((n-1)+1) := congrArg (fun k : ℕ => ((2 : ℝ)^n)^k) (by omega)
      _ = _ := pow_succ _ _
  have hpow' : (4 : ℝ)^m * 2^(n-2*m) = 2^n := by
    rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add, show 2*m + (n-2*m) = n by omega]
  have hx' : (X : ℝ) < D/2 := by
    have H : (n : ℝ)*(n+1) < (2 : ℝ)^n / 2 := by
      have hh := (div_lt_iff₀ (show (0 : ℝ) < 2^n by positivity)).mp hx
      nlinarith [show (0 : ℝ) ≤ n by positivity]
    have hh := mul_lt_mul_of_pos_right H (show (0 : ℝ) < ((2 : ℝ)^n)^(n-1)*2^n by positivity)
    calc
      (X : ℝ) ≤ _ := hX'
      _ < _ := hh
      _ = _ := by unfold D; rw [hpow]; ring
  have hs' : (S : ℝ) > D/2 := by linarith
  have hSpos : 0 < (S : ℝ) := by linarith
  have hYnorm : ((2*m : ℕ) : ℝ)*((n : ℝ)+1)^(2*m)*(((2 : ℝ)^n)^(n-1)*2^n) + 2^n*((m.centralBinom : ℝ)*(((2 : ℝ)^n)^(n-1)*2^(n-2*m))) =
      (((2*m : ℕ) : ℝ) * (((n : ℝ)+1)^(2*m)/2^n) + (m.centralBinom : ℝ)/4^m) * D := by
    have ht : (2 : ℝ)^(n-2*m) = 2^n / 4^m := (eq_div_iff (by positivity)).2 (by rw [mul_comm]; exact hpow')
    rw [ht]
    unfold D
    rw [hpow]
    field_simp
  have hsmall : (B : ℝ) < (ε/2)*D := calc
    _ ≤ (Y : ℝ) := hB'
    _ ≤ _ := hY'
    _ = _ := hYnorm
    _ < _ := mul_lt_mul_of_pos_right (by linarith) hD
  rw [lt_div_iff₀ hSpos]
  have hprod := mul_le_mul_of_nonneg_left hs'.le hε.le
  nlinarith only [hsmall, hprod, hpart']

def support {n M : ℕ} (a : Draw n M) : Finset ℤ := univ.image (value a)

lemma value_mem_box {n : ℕ} {a : Draw n (2^n)} (h : valid a) (i : Fin n) : value a i ∈ box n := by
  have hh := h.2 i
  have hd := digit_bounds (a.1 i)
  have hM : (0 : ℤ) < ((2^n : ℕ) : ℤ) := by positivity
  rw [box, mem_Ioo]
  push_cast at hd hh hM ⊢
  unfold value at hh ⊢
  push_cast at hh ⊢
  by_cases H : i ∈ a.2
  · simp only [H, if_true, sub_self, add_zero]
    constructor <;> omega
  · simp only [H, if_false, zero_sub] at hh ⊢
    constructor <;> omega

lemma support_mem {n : ℕ} {a : Draw n (2^n)} (h : valid a) : support a ∈ (box n).powersetCard n := by
  apply mem_powersetCard.mpr
  constructor
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact value_mem_box h i
  · simp [support, card_image_of_injective _ h.1]

lemma recover {n : ℕ} (f : Fin n → ℤ) (hf : ∀ i, f i ∈ box n) (hi : Function.Injective f) :
    ∃ a : Draw n (2^n), valid a ∧ value a = f := by
  classical
  let M : ℕ := 2^n
  have hbnd (i : Fin n) : -(M : ℤ) < f i ∧ f i < M := by
    simpa [box, M] using hf i
  let d (i : Fin n) : ℤ := if f i < 0 then f i + M else f i
  have hd (i : Fin n) : 0 ≤ d i ∧ d i < M := by
    have h := hbnd i
    by_cases H : f i < 0 <;> simp [d, H] <;> omega
  let c : Draw n M := (fun i => ⟨(d i).toNat, by have H := hd i; omega⟩,
    univ.filter fun i => 0 ≤ f i)
  have hc : value c = f := by
    funext i
    have hd' : ((d i).toNat : ℤ) = d i := Int.toNat_of_nonneg (hd i).1
    have hb : i ∈ c.2 ↔ 0 ≤ f i := by simp [c]
    change ((d i).toNat : ℤ) + ((if i ∈ c.2 then (M : ℤ) else 0) - M) = f i
    rw [hd']
    by_cases H : f i < 0
    · simp [hb, d, H, show ¬ 0 ≤ f i by omega]
    · simp [hb, d, H, show 0 ≤ f i by omega]
  refine ⟨c, ?_, hc⟩
  unfold valid
  rw [hc]
  exact ⟨hi, fun i => ne_of_gt (hbnd i).1⟩

lemma support_count (n : ℕ) (S : Finset ℤ) (hS : S ∈ (box n).powersetCard n)
    (A : Finset (Draw n (2^n))) (hA : ∀ a, a ∈ A ↔ valid a ∧ support a = S) :
    A.card = n.factorial := by
  classical
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
  let f (a : A) (i : Fin n) : S := ⟨value a.val i, by
    rw [← ((hA a.val).mp a.property).2]
    exact mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
  have inj (a : A) : Function.Injective (f a) := by
    intro i j h
    exact ((hA a.val).mp a.property).1.1 (congrArg Subtype.val h)
  have surj (a : A) : Function.Surjective (f a) := by
    intro x
    have hy (z : ℤ) (hz : z ∈ S) : z ∈ support a.val := by
      rw [((hA a.val).mp a.property).2]
      exact hz
    obtain ⟨i, _, hi⟩ := mem_image.mp (hy x.val x.property)
    exact ⟨i, Subtype.ext hi⟩
  let e (a : A) : Fin n ≃ S := Equiv.ofBijective (f a) ⟨inj a, surj a⟩
  have he : Function.Bijective e := by
    constructor
    · intro a c h
      apply Subtype.ext
      apply value_inj
      funext i
      exact congrArg (fun g : Fin n ≃ S => (g i).val) h
    · intro g
      obtain ⟨a, ha, hf⟩ := recover (fun i => (g i).val) (fun i => hsub (g i).property)
        (fun i j hij => g.injective (Subtype.ext hij))
      have hsa : support a = S := by
        ext x
        simp only [support, hf, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          exact (g i).property
        · intro hx
          obtain ⟨i, hi⟩ := g.surjective ⟨x, hx⟩
          exact ⟨i, congrArg Subtype.val hi⟩
      refine ⟨⟨a, (hA a).mpr ⟨ha, hsa⟩⟩, ?_⟩
      ext i
      exact congrFun hf i
  rw [← Fintype.card_coe A, Fintype.card_congr (Equiv.ofBijective e he),
    Fintype.card_equiv (Finset.equivFinOfCardEq hcard).symm, Fintype.card_fin]

lemma draw_count (n : ℕ) (P : Finset (Finset ℤ)) (hP : P ⊆ (box n).powersetCard n)
    (A : Finset (Draw n (2^n))) (hA : ∀ a, a ∈ A ↔ valid a ∧ support a ∈ P) :
    A.card = P.card * n.factorial := by
  classical
  have H : Set.MapsTo (@support n (2^n)) (↑A : Set (Draw n (2^n))) (↑P : Set (Finset ℤ)) := by
    intro a ha
    exact ((hA a).mp ha).2
  rw [card_eq_sum_card_fiberwise H]
  calc
    _ = ∑ _S ∈ P, n.factorial := by
      apply sum_congr rfl
      intro S hS
      apply support_count n S (hP hS)
      intro a
      rw [mem_filter, hA]
      constructor
      · rintro ⟨⟨hv, _⟩, h⟩
        exact ⟨hv, h⟩
      · rintro ⟨hv, he⟩
        exact ⟨⟨hv, he ▸ hS⟩, he⟩
    _ = _ := by simp

lemma support_hit {n M : ℕ} {a : Draw n M} (h : valid a) (b : ℤ) :
    HasSubsetSum (support a) b ↔ anyHit (value a) b := by
  classical
  have hsum (s : Finset (Fin n)) : (s.image (value a)).sum id = ∑ i ∈ s, value a i :=
    sum_image (fun i _ j _ hij => h.1 hij)
  constructor
  · rintro ⟨T, hT, hne, hb⟩
    let s := (univ : Finset (Fin n)).filter fun i => value a i ∈ T
    have he : s.image (value a) = T := by
      ext x
      simp only [mem_image, s, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hx
        obtain ⟨i, _, hi⟩ := mem_image.mp (mem_powerset.mp hT hx)
        exact ⟨i, hi ▸ hx, hi⟩
    refine ⟨s, ?_, ?_⟩
    · have H := he ▸ (show (s.image (value a)).Nonempty ↔ s.Nonempty from image_nonempty)
      exact H.mp hne
    · rw [← hsum, he, hb]
  · rintro ⟨s, hs, hb⟩
    refine ⟨s.image (value a), mem_powerset.mpr (image_subset_image (subset_univ s)), hs.image _, ?_⟩
    rw [hsum, hb]

end OMA.S_mo_150524

open OMA.S_mo_150524

theorem OMA.solution : type_of% @OMA.S_mo_150524.main := by
  classical
  intro ε hε
  obtain ⟨m, hm⟩ := central_small (ε/4) (by positivity)
  have hsmallLim : Tendsto (fun n : ℕ => ((2*m : ℕ) : ℝ)*(((n : ℝ)+1)^(2*m)/2^n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((polynomial_decay (2*m)).const_mul (((2*m : ℕ) : ℝ)))
  have hsmall := hsmallLim.eventually (gt_mem_nhds (show (0 : ℝ) < ε/4 by positivity))
  have hinvalid := (polynomial_decay 2).eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))
  obtain ⟨Ns, hs⟩ := eventually_atTop.mp (show ∀ᶠ n : ℕ in atTop, ((2*m : ℕ) : ℝ)*(((n : ℝ)+1)^(2*m)/2^n) < ε/4 from hsmall)
  obtain ⟨Nx, hx⟩ := eventually_atTop.mp (show ∀ᶠ n : ℕ in atTop, ((n : ℝ)+1)^2/2^n < 1/2 from hinvalid)
  refine ⟨max (max Ns Nx) (max 1 (2*m)), ?_⟩
  intro n hn b _
  have hns : Ns ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnx : Nx ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn1 : 0 < n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnm : 2*m ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  let S := validDraws n
  let B := S.filter fun a => anyHit (value a) b
  let A := S.filter fun a => ¬ anyHit (value a) b
  let X := invalidDraws n
  let Y := encodedHits n b
  have hpart : A.card + B.card = S.card := by
    rw [Nat.add_comm]
    exact card_filter_add_card_filter_not _
  have hS : S.card + X.card = (2^n)^n * 2^n := by
    have H := card_filter_add_card_filter_not (s := (univ : Finset (Draw n (2^n)))) valid
    simpa [validDraws, invalidDraws, X, S] using H
  have hB : B.card ≤ Y.card := by
    apply card_le_card
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
  have h := final_arithmetic n m ε hε hn1 A.card B.card S.card X.card Y.card hpart hS (invalid_count n) hB (hit_count n m b) hnm hm (hs n hns) (hx n hnx)
  let P := (box n).powersetCard n
  let Q := P.filter fun T => ¬ HasSubsetSum T b
  have hdS : S.card = P.card * n.factorial := by
    apply draw_count n P (Subset.rfl)
    intro a
    simp only [S, validDraws, mem_filter, mem_univ, true_and]
    exact ⟨fun hv => ⟨hv, support_mem hv⟩, And.left⟩
  have hdA : A.card = Q.card * n.factorial := by
    apply draw_count n Q (filter_subset _ _)
    intro a
    simp only [A, S, validDraws, Q, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hv, hh⟩
      exact ⟨hv, support_mem hv, fun hit => hh ((support_hit hv b).mp hit)⟩
    · rintro ⟨hv, _, hh⟩
      exact ⟨hv, fun hit => hh ((support_hit hv b).mpr hit)⟩
  rw [hdA, hdS, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (show (n.factorial : ℝ) ≠ 0 by positivity)] at h
  exact h