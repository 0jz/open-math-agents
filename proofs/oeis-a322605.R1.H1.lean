import OMAReductions.R_oeis_a322605_R1

-- Step oeis-a322605.R1.H1: hypothesis H1 of reduction oeis-a322605.R1
-- Credit: @green-notes
-- H1 := ∀ k : ℕ, k ≤ 44 →     (P k ↔ k ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 24, 29, 34, 39, 44} : Finset ℕ))

open OMA.S_oeis_a322605

private def countPairs : List ℕ → ℕ → ℕ
  | [], _ => 0
  | y :: xs, p => xs.countP (fun x => decide (x + y = p)) + countPairs xs p

private lemma countP_eq_card_filter {l : List ℕ} (hl : l.Nodup) (q : ℕ → Prop) [DecidablePred q] :
    l.countP (fun x => decide (q x)) = (l.toFinset.filter q).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.countP_cons, List.toFinset_cons, Finset.filter_insert]
    have ha : a ∉ t.toFinset.filter q := by simp [hl.1]
    by_cases hq : q a
    · simp [hq, Finset.card_insert_of_notMem ha, ih hl.2]
    · simp [hq, ih hl.2]

private lemma reps_eq_countPairs {l : List ℕ} (hl : l.Pairwise (· > ·)) (p : ℕ) :
    reps l p = countPairs l p := by
  induction l with
  | nil => simp [reps, countPairs]
  | cons y xs ih =>
    rw [List.pairwise_cons] at hl
    have hxs_nodup : xs.Nodup := hl.2.imp (fun h => ne_of_gt h)
    have hy_not_mem : y ∉ xs := fun h => absurd (hl.1 y h) (Nat.lt_irrefl y)
    let S := (xs.toFinset ×ˢ xs.toFinset).filter fun q : ℕ × ℕ => q.1 < q.2 ∧ q.1 + q.2 = p
    let T := (xs.toFinset.filter fun x => x + y = p).image (fun x => (x, y))
    have hst : ((y :: xs).toFinset ×ˢ (y :: xs).toFinset).filter (fun q : ℕ × ℕ => q.1 < q.2 ∧ q.1 + q.2 = p) =
        T ∪ S := by
      ext ⟨a, b⟩
      simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_union, Finset.mem_image, List.mem_toFinset, T, S]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab, hsum⟩
        rcases ha with rfl | ha
        · rcases hb with rfl | hb
          · omega
          · exact absurd (hl.1 b hb) (by omega)
        · rcases hb with rfl | hb
          · left; exact ⟨a, ⟨ha, hsum⟩, rfl⟩
          · right; exact ⟨⟨ha, hb⟩, hab, hsum⟩
      · rintro (⟨x, ⟨hx, hsum⟩, hxy⟩ | ⟨⟨ha, hb⟩, hab, hsum⟩)
        · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
          exact ⟨⟨Or.inr hx, Or.inl rfl⟩, hl.1 _ hx, hsum⟩
        · exact ⟨⟨Or.inr ha, Or.inr hb⟩, hab, hsum⟩
    have hdisj : Disjoint T S := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ hT hS
      simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, T] at hT
      rcases hT with ⟨x, _, hxy⟩
      cases hxy
      have hS_mem := (Finset.mem_filter.mp hS).1
      exact hy_not_mem (List.mem_toFinset.mp (Finset.mem_product.mp hS_mem).2)
    have hcardT : T.card = xs.countP (fun x => decide (x + y = p)) := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      exact (countP_eq_card_filter hxs_nodup (fun x => x + y = p)).symm
    have hS_eq : S.card = reps xs p := rfl
    unfold reps
    rw [hst, Finset.card_union_of_disjoint hdisj, hcardT, hS_eq, ih hl.2]
    rfl

private lemma next_eq_of_cert {l : List ℕ} (hl : l.Pairwise (· > ·)) (v : ℕ)
    (hv_gt : l.headD 0 < v) (hv_rep : countPairs l v = 1)
    (hmin : ∀ p ∈ List.range v, l.headD 0 < p → countPairs l p ≠ 1) :
    next l = v := by
  unfold next
  apply le_antisymm
  · apply Nat.sInf_le
    change l.headD 0 < v ∧ reps l v = 1
    rw [reps_eq_countPairs hl]
    exact ⟨hv_gt, hv_rep⟩
  · apply le_csInf
    · exact ⟨v, hv_gt, by rw [reps_eq_countPairs hl]; exact hv_rep⟩
    · intro p ⟨hp_gt, hp_rep⟩
      by_contra hlt
      have hlt' : p < v := Nat.lt_of_not_ge hlt
      rw [reps_eq_countPairs hl] at hp_rep
      exact hmin p (List.mem_range.mpr hlt') hp_gt hp_rep

private lemma next_gt_head_of_props {l : List ℕ} (hl : l.Pairwise (· > ·))
    (hlen : 2 ≤ l.length) (hpos : ∀ x ∈ l, 0 < x) :
    l.headD 0 < next l := by
  rcases l with _ | ⟨b, _ | ⟨a, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · have hba : a < b := (List.pairwise_cons.mp hl).1 a (by simp)
    have hrest : ∀ x ∈ rest, x < a := (List.pairwise_cons.mp (List.pairwise_cons.mp hl).2).1
    have ha_pos : 0 < a := hpos a (by simp)
    have hmem : a + b ∈ {p : ℕ | (b :: a :: rest).headD 0 < p ∧ reps (b :: a :: rest) p = 1} := by
      refine ⟨by simpa using ha_pos, ?_⟩
      unfold reps
      have hsub : ((b :: a :: rest).toFinset ×ˢ (b :: a :: rest).toFinset).filter
          (fun q : ℕ × ℕ => q.1 < q.2 ∧ q.1 + q.2 = a + b) = {(a, b)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_cons,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, hy⟩, hxy, hsum⟩
          rcases hy with rfl | rfl | hy
          · omega
          · rcases hx with rfl | rfl | hx
            · omega
            · omega
            · have := hrest x hx; omega
          · have hy' := hrest y hy
            rcases hx with rfl | rfl | hx
            · omega
            · omega
            · have hx' := hrest x hx; omega
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨Or.inr (Or.inl rfl), Or.inl rfl⟩, hba, rfl⟩
      rw [hsub, Finset.card_singleton]
    exact (Nat.sInf_mem ⟨a + b, hmem⟩).1

private lemma ulamL_props (k : ℕ) :
    (ulamL k).Pairwise (· > ·) ∧ 2 ≤ (ulamL k).length ∧ ∀ x ∈ ulamL k, 0 < x := by
  induction k with
  | zero =>
    refine ⟨by decide, by decide, ?_⟩
    intro x hx
    simp [ulamL] at hx
    rcases hx with rfl | rfl <;> decide
  | succ k ih =>
    rcases ih with ⟨hpw, hlen, hpos⟩
    have hgt : (ulamL k).headD 0 < next (ulamL k) := next_gt_head_of_props hpw hlen hpos
    have hhd : ∀ x ∈ ulamL k, x ≤ (ulamL k).headD 0 := by
      rcases h : ulamL k with _ | ⟨b, t⟩
      · simp [h] at hlen
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp
        · exact le_of_lt ((List.pairwise_cons.mp (h ▸ hpw)).1 x hx)
    refine ⟨?_, ?_, ?_⟩
    · rw [ulamL, List.pairwise_cons]
      exact ⟨fun x hx => lt_of_le_of_lt (hhd x hx) hgt, hpw⟩
    · simp [ulamL]; omega
    · intro x hx
      simp [ulamL] at hx
      rcases hx with rfl | hx
      · exact lt_of_le_of_lt (Nat.zero_le _) hgt
      · exact hpos x hx

private def u13 : List ℕ := [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1]

private lemma ulamL_13 : ulamL 13 = u13 := by
  have step : ∀ (k v : ℕ) (l : List ℕ), ulamL k = l →
      l.headD 0 < v → countPairs l v = 1 →
      (∀ p ∈ List.range v, l.headD 0 < p → countPairs l p ≠ 1) →
      ulamL (k + 1) = v :: l := by
    intro k v l hk hgt hrep hmin
    have hpw := (ulamL_props k).1
    rw [hk] at hpw
    rw [ulamL, hk, next_eq_of_cert hpw v hgt hrep hmin]
  have h0 : ulamL 0 = [2, 1] := rfl
  have h1 := step 0 3 [2, 1] h0 (by decide) (by decide) (by decide)
  have h2 := step 1 4 _ h1 (by decide) (by decide) (by decide)
  have h3 := step 2 6 _ h2 (by decide) (by decide) (by decide)
  have h4 := step 3 8 _ h3 (by decide) (by decide) (by decide)
  have h5 := step 4 11 _ h4 (by decide) (by decide) (by decide)
  have h6 := step 5 13 _ h5 (by decide) (by decide) (by decide)
  have h7 := step 6 16 _ h6 (by decide) (by decide) (by decide)
  have h8 := step 7 18 _ h7 (by decide) (by decide) (by decide)
  have h9 := step 8 26 _ h8 (by decide) (by decide) (by decide)
  have h10 := step 9 28 _ h9 (by decide) (by decide) (by decide)
  have h11 := step 10 36 _ h10 (by decide) (by decide) (by decide)
  have h12 := step 11 38 _ h11 (by decide) (by decide) (by decide)
  exact step 12 47 _ h12 (by decide) (by decide) (by decide)

private lemma ulamL_head_ge_47 {k : ℕ} (hk : 13 ≤ k) : 47 ≤ (ulamL k).headD 0 := by
  induction k, hk using Nat.le_induction with
  | base => simp [ulamL_13, u13]
  | succ m hm ih =>
    have hp := ulamL_props m
    have hgt := next_gt_head_of_props hp.1 hp.2.1 hp.2.2
    simp only [ulamL, List.headD_cons]
    omega

private lemma ulamL_subset_of_le {a b : ℕ} (hab : a ≤ b) : ulamL a ⊆ ulamL b := by
  induction b, hab using Nat.le_induction with
  | base => exact fun z hz => hz
  | succ t _ iht => exact fun w hw => List.mem_cons_of_mem _ (iht hw)

private lemma isUlam_iff_mem_u13 {x : ℕ} (hx : x ≤ 46) : IsUlam x ↔ x ∈ u13 := by
  constructor
  · rintro ⟨k, hxk⟩
    by_cases hk : k ≤ 13
    · have h13 := ulamL_subset_of_le hk hxk
      rwa [ulamL_13] at h13
    · have hk13 : 13 ≤ k := by omega
      clear hk
      induction k, hk13 using Nat.le_induction with
      | base => rwa [← ulamL_13]
      | succ m hm ih =>
        rw [ulamL, List.mem_cons] at hxk
        rcases hxk with rfl | hxm
        · have hp := ulamL_props m
          have hgt := next_gt_head_of_props hp.1 hp.2.1 hp.2.2
          have h47 := ulamL_head_ge_47 hm
          omega
        · exact ih hxm
  · intro hx13
    exact ⟨13, by rwa [ulamL_13]⟩

private def pBool (k : ℕ) : Bool :=
  (u13.any (fun u => decide (k ≤ 2 * u ∧ u < k))) &&
    (u13.all (fun u => !(decide (k ≤ 2 * u ∧ u < k)) || decide ((k - u) ∈ u13)))

private lemma p_iff_pBool {k : ℕ} (hk : k ≤ 44) : P k ↔ pBool k = true := by
  unfold P pBool
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u, hu, h1, h2⟩, hall⟩
    have hu13 : u ∈ u13 := (isUlam_iff_mem_u13 (by omega)).mp hu
    refine ⟨⟨u, hu13, h1, h2⟩, fun v hv13 => ?_⟩
    by_cases hcond : k ≤ 2 * v ∧ v < k
    · right
      have hv : IsUlam v := (isUlam_iff_mem_u13 (by omega)).mpr hv13
      exact (isUlam_iff_mem_u13 (by omega)).mp (hall v hv hcond.1 hcond.2)
    · left; exact hcond
  · rintro ⟨⟨u, hu13, h1, h2⟩, hall⟩
    have hu : IsUlam u := (isUlam_iff_mem_u13 (by omega)).mpr hu13
    refine ⟨⟨u, hu, h1, h2⟩, fun v hv h1' h2' => ?_⟩
    have hv13 : v ∈ u13 := (isUlam_iff_mem_u13 (by omega)).mp hv
    rcases hall v hv13 with hbad | hmem
    · exact absurd ⟨h1', h2'⟩ hbad
    · exact (isUlam_iff_mem_u13 (by omega)).mpr hmem

private lemma pBool_spec :
    ∀ k ∈ List.range 45,
      (pBool k = true ↔ k ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 24, 29, 34, 39, 44]) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a322605_R1.H1 := by
  intro k hk
  rw [p_iff_pBool hk, pBool_spec k (List.mem_range.mpr (by omega))]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
