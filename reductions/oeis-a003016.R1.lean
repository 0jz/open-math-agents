import OMAStatements.S_oeis_a003016

namespace OMA.R_oeis_a003016_R1

open Finset

private theorem choose_succ_row_lt {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    n.choose k < (n + 1).choose k := by
  have hpred : k - 1 ≤ n := Nat.le_trans (Nat.sub_le k 1) hn
  rw [Nat.choose_succ_left n k hk]
  exact Nat.lt_add_of_pos_left (Nat.choose_pos hpred)

theorem choose_row_inj {r s k : ℕ} (hk : 0 < k) (hr : k ≤ r) (hs : k ≤ s)
    (heq : r.choose k = s.choose k) : r = s := by
  rcases lt_trichotomy r s with hrs | rfl | hrs
  · exact absurd heq ((choose_succ_row_lt hk hr).trans_le
      (Nat.choose_le_choose k (Nat.succ_le_of_lt hrs))).ne
  · rfl
  · exact absurd heq ((choose_succ_row_lt hk hs).trans_le
      (Nat.choose_le_choose k (Nat.succ_le_of_lt hrs))).ne.symm

private theorem choose_column_mono {n i j : ℕ} (hij : i ≤ j) (hj : 2 * j ≤ n) :
    n.choose i ≤ n.choose j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem choose_primePower_lower {n r k p : ℕ} (hk : 3 ≤ k) (hhalf : 2 * k ≤ r)
    (hval : r.choose k = n) : (p ^ n.factorization p).choose 3 ≤ n := by
  have hpow : p ^ (r.choose k).factorization p ≤ r :=
    Nat.pow_factorization_choose_le (p := p) (n := r) (k := k) (by omega : 0 < r)
  rw [hval] at hpow
  calc
    (p ^ n.factorization p).choose 3 ≤ r.choose 3 := Nat.choose_le_choose 3 hpow
    _ ≤ r.choose k := choose_column_mono hk hhalf
    _ = n := hval

private theorem card_first_two_columns {n : ℕ} (hn : 2 ≤ n) (s : Finset (ℕ × ℕ))
    (hs : ∀ rk ∈ s, rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n ∧ rk.2 < 3) :
    s.card ≤ 2 := by
  have hbound : s.card ≤ (Icc (1 : ℕ) 2).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro rk hrk
      obtain ⟨_, hval, hk⟩ := hs rk hrk
      have hpos : rk.2 ≠ 0 := by
        intro hzero
        simp [hzero] at hval
        omega
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · rintro ⟨r, k⟩ hmem ⟨s, j⟩ hmem' hkj
      change k = j at hkj
      subst j
      obtain ⟨hr, hval, _⟩ := hs (r, k) hmem
      obtain ⟨hs', hval', _⟩ := hs (s, k) hmem'
      have hpos : 0 < k := by
        by_contra! h
        have : k = 0 := by omega
        simp [this] at hval
        omega
      have hrs : r = s := choose_row_inj hpos hr hs' (hval.trans hval'.symm)
      rw [hrs]
  simpa using hbound

private theorem card_at_most_double_left_half (n : ℕ) :
    OMA.S_oeis_a003016.a n ≤ 2 *
      #{rk ∈ range (n + 1) ×ˢ range (n + 1) |
        2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n} := by
  let hits := {rk ∈ range (n + 1) ×ˢ range (n + 1) |
    rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n}
  let left := {rk ∈ range (n + 1) ×ˢ range (n + 1) |
    2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n}
  let reflect (rk : ℕ × ℕ) := (rk.1, rk.1 - rk.2)
  have hsubset : hits ⊆ left ∪ left.image reflect := by
    rintro ⟨r, k⟩ hrk
    have hmem : r ≤ n ∧ k ≤ n ∧ k ≤ r ∧ r.choose k = n := by
      simpa [hits, mem_filter, mem_product, mem_range, Nat.lt_succ_iff, and_assoc] using hrk
    obtain ⟨hr, hk, hkr, hval⟩ := hmem
    apply mem_union.mpr
    by_cases hhalf : 2 * k ≤ r
    · exact Or.inl (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, hhalf, hval⟩)
    · apply Or.inr
      apply mem_image.mpr
      refine ⟨(r, r - k), ?_, ?_⟩
      · have hhalf' : 2 * (r - k) ≤ r := by omega
        have hbound : r - k ≤ n := by omega
        have hval' : r.choose (r - k) = n := (Nat.choose_symm hkr).trans hval
        exact mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, hhalf', hval'⟩
      · exact Prod.ext rfl (by dsimp [reflect]; omega)
  change hits.card ≤ 2 * left.card
  calc
    hits.card ≤ (left ∪ left.image reflect).card := card_le_card hsubset
    _ ≤ left.card + (left.image reflect).card := card_union_le ..
    _ ≤ 2 * left.card := by
      have himage : (left.image reflect).card ≤ left.card := card_image_le
      omega

private theorem card_le_of_deep_left_bound {n C : ℕ} (hn : 2 ≤ n)
    (h : ∀ s : Finset (ℕ × ℕ),
      (∀ rk ∈ s, rk.1 ≤ n ∧ 3 ≤ rk.2 ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n) →
      s.card ≤ C) :
    OMA.S_oeis_a003016.a n ≤ 2 * (2 + C) := by
  let left := {rk ∈ range (n + 1) ×ˢ range (n + 1) |
    2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n}
  have hLeft : ∀ rk ∈ left, rk.1 ≤ n ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n := by
    intro rk hrk
    obtain ⟨hr, _, hhalf, hval⟩ :
        rk.1 ≤ n ∧ rk.2 ≤ n ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n := by
      simpa [left, mem_filter, mem_product, mem_range, Nat.lt_succ_iff, and_assoc] using hrk
    exact ⟨hr, hhalf, hval⟩
  let P := fun rk : ℕ × ℕ => rk.2 < 3
  have hLow : (left.filter P).card ≤ 2 := card_first_two_columns hn _ (by
    intro rk hrk
    obtain ⟨hmem, hk⟩ := mem_filter.mp hrk
    obtain ⟨_, hhalf, hval⟩ := hLeft rk hmem
    exact ⟨by omega, hval, hk⟩)
  have hHigh : (left.filter fun rk => ¬ P rk).card ≤ C := h _ (by
    intro rk hrk
    obtain ⟨hmem, hk⟩ := mem_filter.mp hrk
    obtain ⟨hr, hhalf, hval⟩ := hLeft rk hmem
    exact ⟨hr, Nat.le_of_not_gt hk, hhalf, hval⟩)
  have hsum := left.card_filter_add_card_filter_not P
  have hleftBound : left.card ≤ 2 + C := by omega
  exact (card_at_most_double_left_half n).trans (Nat.mul_le_mul_left 2 hleftBound)

theorem multiplicity_le_four_of_large_primePower {n p : ℕ} (hn : 2 ≤ n)
    (hp : n < (p ^ n.factorization p).choose 3) : OMA.S_oeis_a003016.a n ≤ 4 := by
  apply card_le_of_deep_left_bound (C := 0) hn
  intro s hs
  have hempty : s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro rk hrk
    obtain ⟨_, hk, hhalf, hval⟩ := hs rk hrk
    exact (not_le_of_gt hp) (choose_primePower_lower hk hhalf hval)
  simp [hempty]

-- Matomäki, Radziwiłł, Shao, Tao, and Teräväinen, arXiv:2106.03335,
-- Theorem 1.3 with epsilon = 1/12, with the finitely many small n absorbed into C.
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ s : Finset (ℕ × ℕ),
    (∀ rk ∈ s, rk.1 ≤ n ∧ 3 ≤ rk.2 ∧ 2 * rk.2 ≤ rk.1 ∧
      rk.1.choose rk.2 = n ∧
      Real.exp (Real.log (rk.1 : ℝ) ^ ((3 : ℝ) / 4)) ≤ (rk.2 : ℝ)) →
    s.card ≤ C

-- Near the edge it suffices to consider values whose exact prime-power factors q
-- all satisfy choose(q,3) ≤ n. The first two columns are counted separately.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n →
    (∀ p : ℕ, (p ^ n.factorization p).choose 3 ≤ n) →
    ∀ s : Finset (ℕ × ℕ),
    (∀ rk ∈ s, rk.1 ≤ n ∧ 3 ≤ rk.2 ∧ 2 * rk.2 ≤ rk.1 ∧
      rk.1.choose rk.2 = n ∧
      (rk.2 : ℝ) < Real.exp (Real.log (rk.1 : ℝ) ^ ((3 : ℝ) / 4))) →
    s.card ≤ C

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a003016.main := by
  classical
  rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
  refine ⟨max 4 (2 * (2 + (C₁ + C₂))), fun n => ?_⟩
  by_cases hn : 2 ≤ n
  · by_cases hq : ∀ p : ℕ, (p ^ n.factorization p).choose 3 ≤ n
    · refine (card_le_of_deep_left_bound (C := C₁ + C₂) hn ?_).trans (le_max_right _ _)
      intro s hs
      let P (rk : ℕ × ℕ) := Real.exp (Real.log (rk.1 : ℝ) ^ ((3 : ℝ) / 4)) ≤ (rk.2 : ℝ)
      have hInterior : (s.filter P).card ≤ C₁ := h₁ n hn _ (by
        intro rk hrk
        obtain ⟨hmem, hcut⟩ := mem_filter.mp hrk
        obtain ⟨hr, hk, hh, hval⟩ := hs rk hmem
        exact ⟨hr, hk, hh, hval, hcut⟩)
      have hEdge : (s.filter fun rk => ¬ P rk).card ≤ C₂ := h₂ n hn hq _ (by
        intro rk hrk
        obtain ⟨hmem, hcut⟩ := mem_filter.mp hrk
        obtain ⟨hr, hk, hh, hval⟩ := hs rk hmem
        exact ⟨hr, hk, hh, hval, lt_of_not_ge hcut⟩)
      have hsum := s.card_filter_add_card_filter_not P
      omega
    · obtain ⟨p, hp⟩ := not_forall.mp hq
      exact (multiplicity_le_four_of_large_primePower hn (lt_of_not_ge hp)).trans (le_max_left _ _)
  · have hsmall : n = 0 ∨ n = 1 := by omega
    have hbound : OMA.S_oeis_a003016.a n ≤ 4 := by
      rcases hsmall with rfl | rfl <;> decide
    exact hbound.trans (le_max_left _ _)

end OMA.R_oeis_a003016_R1
