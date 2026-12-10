import OMAReductions.R_opg_wide_partition_conjecture_R2_H2_R1

-- Reduction opg-wide-partition-conjecture.R2.H2.R1.H1.R1 of step opg-wide-partition-conjecture.R2.H2.R1.H1
-- Credit: @saques

/-!
# The no-free-slot residual with `1` as a part: the case `a = 3` is closed

Write the partition as `hi ++ a :: a :: lo` (`decompose_unique_double`).

* `a = 2` cannot occur: the subpartition `{2, 2, 1}` is not wide.
* `a = 3` is proved here. The subpartition `{3, 3, 2, 1}` is not wide, so `lo = [1]`; the
  no-free-slot hypothesis at `v = 2` then puts `5` among the parts, and the subpartition
  `{5, 4, 3, 3, 1}` is not wide, so `4` is not a part. Every part of `hi` is therefore at least `5`.
  The tableau fills each row of `hi` backwards (`T i j = λᵢ - j`, cell sum `λᵢ ≥ 5`) and the
  three low rows with `[2, 3, 1]`, `[3, 1, 2]`, `[1]`, whose cell sums `T i j + j` are at most `4`.
  So no column repeats an entry.
* What remains is `a = 4` (`H1`) and `a ≥ 5` (`H2`), with the same hypotheses.

Computer experiments (all wide members of the family with `n ≤ 31`) show that for `a ≥ 4` the rows
of `hi` can no longer all be filled backwards: some of them need a cyclic shift.
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H2_R1_H1_R1

open OMA.S_opg_wide_partition_conjecture OMA.R_opg_wide_partition_conjecture_R2_H2_R1

/-- The residual with doubled part `a = 4`: the parts below `4` are exactly `{1}` and the
parts `5` and `8` occur (then `6` and `7` occur too, by the no-free-slot hypothesis). -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ), a = 4 →
    lam.parts.count a = 2 →
    (∀ b ≠ a, lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    (∃ b ∈ lam.parts, a < b) →
    (∀ v, 1 ≤ v → v < a → v ∈ lam.parts ∨ v + a ∈ lam.parts) →
    1 ∈ lam.parts →
    IsWide lam.parts → 2 ∉ lam.parts → 3 ∉ lam.parts → 5 ∈ lam.parts → 8 ∈ lam.parts →
    IsLatin lam.parts

/-- The residual with doubled part `a ≥ 5`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ), 5 ≤ a →
    lam.parts.count a = 2 →
    (∀ b ≠ a, lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    (∃ b ∈ lam.parts, a < b) →
    (∀ v, 1 ≤ v → v < a → v ∈ lam.parts ∨ v + a ∈ lam.parts) →
    1 ∈ lam.parts →
    IsWide lam.parts → IsLatin lam.parts

lemma low3_row (k j : ℕ) (hk : k < 3) (hj : j < [3, 3, 1].getD k 0) :
    1 ≤ (([[2, 3, 1], [3, 1, 2], [1]].getD k []).getD j 0) ∧
    (([[2, 3, 1], [3, 1, 2], [1]].getD k []).getD j 0) ≤ [3, 3, 1].getD k 0 ∧
    (([[2, 3, 1], [3, 1, 2], [1]].getD k []).getD j 0) + j ≤ 4 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · change j < 3 at hj; interval_cases j <;> decide
  · change j < 3 at hj; interval_cases j <;> decide
  · change j < 1 at hj; interval_cases j; decide

lemma low3_inj (k j j' : ℕ) (hk : k < 3) (hj : j < [3, 3, 1].getD k 0)
    (hj' : j' < [3, 3, 1].getD k 0)
    (h : (([[2, 3, 1], [3, 1, 2], [1]].getD k []).getD j 0) =
      (([[2, 3, 1], [3, 1, 2], [1]].getD k []).getD j' 0)) : j = j' := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · change j < 3 at hj; change j' < 3 at hj'
    interval_cases j <;> interval_cases j' <;> simp_all
  · change j < 3 at hj; change j' < 3 at hj'
    interval_cases j <;> interval_cases j' <;> simp_all
  · change j < 1 at hj; change j' < 1 at hj'
    omega

lemma low3_col (k k' j : ℕ) (hk : k < 3) (hk' : k' < 3) (hne : k ≠ k')
    (hj : j < [3, 3, 1].getD k 0) (hj' : j < [3, 3, 1].getD k' 0) :
    (([[2, 3, 1], [3, 1, 2], [1]].getD k []).getD j 0) ≠
      (([[2, 3, 1], [3, 1, 2], [1]].getD k' []).getD j 0) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show k' = 0 ∨ k' = 1 ∨ k' = 2 by omega) with rfl | rfl | rfl <;>
  first
  | exact absurd rfl hne
  | (have hj3 : j < 3 := by
       have h : ∀ k : ℕ, k < 3 → [3, 3, 1].getD k 0 ≤ 3 := by decide
       exact lt_of_lt_of_le hj (h _ (by omega))
     interval_cases j <;> simp_all)

/-- `hi ++ [3, 3, 1]` is Latin when `hi` is strictly decreasing with every part at least `5`. -/
theorem latin_a3 (hi : List ℕ) (hhi : hi.Pairwise (· > ·)) (h5 : ∀ d ∈ hi, 5 ≤ d) :
    IsLatin ((hi ++ [3, 3, 1] : List ℕ) : Multiset ℕ) := by
  classical
  set m : Multiset ℕ := ((hi ++ [3, 3, 1] : List ℕ) : Multiset ℕ) with hm
  have hdec : (hi ++ 3 :: 3 :: [1]).Pairwise (· ≥ ·) :=
    pairwise_ge_doubled hhi (by simp) (fun d hd => by have := h5 d hd; omega) (by simp)
  have hrow : sortedParts m = hi ++ [3, 3, 1] := by
    rw [hm]; exact sortedParts_coe_eq hdec
  have hlen_hi : ∀ i, i < hi.length → rowLen m i = hi.getD i 0 := by
    intro i hi'
    rw [rowLen, hrow, List.getD_append _ _ 0 i hi']
  have hlen_lo : ∀ i, hi.length ≤ i → rowLen m i = [3, 3, 1].getD (i - hi.length) 0 := by
    intro i hi'
    rw [rowLen, hrow, List.getD_append_right _ _ 0 i hi']
  have hmem : ∀ i, i < hi.length → hi.getD i 0 ∈ hi := by
    intro i hi'
    rw [List.getD_eq_getElem (l := hi) (d := 0) hi']
    exact List.getElem_mem hi'
  have hinj : ∀ i i', i < hi.length → i' < hi.length → hi.getD i 0 = hi.getD i' 0 → i = i' := by
    intro i i' h1 h2 h
    rw [List.getD_eq_getElem (l := hi) (d := 0) h1, List.getD_eq_getElem (l := hi) (d := 0) h2] at h
    have hnd : hi.Nodup := hhi.imp (fun h => by omega)
    exact (hnd.getElem_inj_iff).mp h
  have hlo_len : ∀ k, 3 ≤ k → [3, 3, 1].getD k 0 = 0 := by
    intro k hk
    rw [List.getD_eq_default _ _ (by simpa using hk)]
  refine ⟨fun i j => if i < hi.length then hi.getD i 0 - j else (([[2, 3, 1], [3, 1, 2], [1]].getD (i - hi.length) []).getD j 0),
    ?_, ?_⟩
  · intro i
    by_cases hi' : i < hi.length
    · rw [hlen_hi i hi']
      refine ⟨?_, ?_⟩
      · intro j hj
        simp only [hi', if_true, Finset.mem_Icc]
        omega
      · intro j hj j' hj' h
        simp only [hi', if_true] at h
        simp only [Set.mem_Iio] at hj hj'
        omega
    · have hge : hi.length ≤ i := by omega
      rw [hlen_lo i hge]
      by_cases hk : i - hi.length < 3
      · refine ⟨?_, ?_⟩
        · intro j hj
          simp only [hi', if_false, Finset.mem_Icc]
          have := low3_row (i - hi.length) j hk hj
          omega
        · intro j hj j' hj' h
          simp only [hi', if_false] at h
          exact low3_inj (i - hi.length) j j' hk hj hj' h
      · rw [hlo_len _ (by omega)]
        refine ⟨fun j hj => absurd hj (by omega), ?_⟩
        intro j hj
        simp at hj
  · intro i i' j hne hj hj'
    by_cases hi1 : i < hi.length <;> by_cases hi2 : i' < hi.length
    · simp only [hi1, hi2, if_true]
      rw [hlen_hi i hi1] at hj
      rw [hlen_hi i' hi2] at hj'
      intro h
      apply hne
      apply hinj i i' hi1 hi2
      omega
    · simp only [hi1, hi2, if_true, if_false]
      rw [hlen_hi i hi1] at hj
      have hge : hi.length ≤ i' := by omega
      rw [hlen_lo i' hge] at hj'
      have hk : i' - hi.length < 3 := by
        by_contra hk
        rw [hlo_len _ (by omega)] at hj'
        omega
      have h1 := low3_row (i' - hi.length) j hk hj'
      have h2 := h5 _ (hmem i hi1)
      omega
    · simp only [hi1, hi2, if_true, if_false]
      rw [hlen_hi i' hi2] at hj'
      have hge : hi.length ≤ i := by omega
      rw [hlen_lo i hge] at hj
      have hk : i - hi.length < 3 := by
        by_contra hk
        rw [hlo_len _ (by omega)] at hj
        omega
      have h1 := low3_row (i - hi.length) j hk hj
      have h2 := h5 _ (hmem i' hi2)
      omega
    · simp only [hi1, hi2, if_false]
      have hge : hi.length ≤ i := by omega
      have hge' : hi.length ≤ i' := by omega
      rw [hlen_lo i hge] at hj
      rw [hlen_lo i' hge'] at hj'
      have hk : i - hi.length < 3 := by
        by_contra hk
        rw [hlo_len _ (by omega)] at hj
        omega
      have hk' : i' - hi.length < 3 := by
        by_contra hk
        rw [hlo_len _ (by omega)] at hj'
        omega
      exact low3_col _ _ j hk hk' (by omega) hj hj'

/-- `conjugate` of a list-built multiset, computed on the list. -/
lemma conjugate_coe (l : List ℕ) :
    conjugate (↑l : Multiset ℕ) = (List.range (l.foldr max 0)).map (fun j => l.countP (fun p => j < p)) := by
  simp [conjugate, Multiset.sup_coe, Multiset.coe_countP]

/-- A subpartition given by a list of values, each occurring at most as often as in `lam`. -/
lemma sub_le {n : ℕ} (lam : Nat.Partition n) (l : List ℕ)
    (h : ∀ x, l.count x ≤ lam.parts.count x) : (↑l : Multiset ℕ) ≤ lam.parts := by
  rw [Multiset.le_iff_count]
  intro x
  simpa using h x

lemma one_le_count {n : ℕ} {lam : Nat.Partition n} {x : ℕ} (hx : x ∈ lam.parts) :
    1 ≤ lam.parts.count x := Multiset.count_pos.mpr hx

theorem a2_impossible {n : ℕ} (lam : Nat.Partition n) (ha : lam.parts.count 2 = 2)
    (h1 : 1 ∈ lam.parts) (hw : IsWide lam.parts) : False := by
  have hle : (↑[2, 2, 1] : Multiset ℕ) ≤ lam.parts := by
    apply sub_le
    intro x
    by_cases h2 : x = 2
    · subst h2; simp [ha]
    by_cases h1' : x = 1
    · subst h1'; simpa using one_le_count h1
    · simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
  have hd := hw _ hle 1
  rw [conjugate_coe, sortedParts_coe_eq (by decide)] at hd
  revert hd
  decide

theorem two_not_mem {n : ℕ} (lam : Nat.Partition n) (ha : lam.parts.count 3 = 2)
    (h1 : 1 ∈ lam.parts) (hw : IsWide lam.parts) : 2 ∉ lam.parts := by
  intro h2
  have hle : (↑[3, 3, 2, 1] : Multiset ℕ) ≤ lam.parts := by
    apply sub_le
    intro x
    by_cases h3 : x = 3
    · subst h3; simp [ha]
    by_cases h2' : x = 2
    · subst h2'; simpa using one_le_count h2
    by_cases h1' : x = 1
    · subst h1'; simpa using one_le_count h1
    · simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
  have hd := hw _ hle 1
  rw [conjugate_coe, sortedParts_coe_eq (by decide)] at hd
  revert hd
  decide

theorem four_not_mem {n : ℕ} (lam : Nat.Partition n) (ha : lam.parts.count 3 = 2)
    (h1 : 1 ∈ lam.parts) (h5 : 5 ∈ lam.parts) (hw : IsWide lam.parts) : 4 ∉ lam.parts := by
  intro h4
  have hle : (↑[5, 4, 3, 3, 1] : Multiset ℕ) ≤ lam.parts := by
    apply sub_le
    intro x
    by_cases h3 : x = 3
    · subst h3; simp [ha]
    by_cases h5' : x = 5
    · subst h5'; simpa using one_le_count h5
    by_cases h4' : x = 4
    · subst h4'; simpa using one_le_count h4
    by_cases h1' : x = 1
    · subst h1'; simpa using one_le_count h1
    · simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
  have hd := hw _ hle 3
  rw [conjugate_coe, sortedParts_coe_eq (by decide)] at hd
  revert hd
  decide

/-- A list `B` of parts at most `K`, filled by the rows of `F` with every cell sum
`entry + column` at most `K`, glued under strictly decreasing parts `hi` all above `K` (each
filled backwards, cell sum `λᵢ > K`) gives a Latin multiset. -/
theorem latin_block (hi B : List ℕ) (F : List (List ℕ)) (K : ℕ)
    (hhi : hi.Pairwise (· > ·)) (hK : ∀ d ∈ hi, K < d)
    (hB : B.Pairwise (· ≥ ·)) (hBK : ∀ d ∈ B, d ≤ K)
    (h1 : ∀ k < B.length, ∀ j < B.getD k 0,
      1 ≤ (F.getD k []).getD j 0 ∧ (F.getD k []).getD j 0 ≤ B.getD k 0 ∧
        (F.getD k []).getD j 0 + j ≤ K)
    (h2 : ∀ k < B.length, ∀ j < B.getD k 0, ∀ j' < B.getD k 0,
      (F.getD k []).getD j 0 = (F.getD k []).getD j' 0 → j = j')
    (h3 : ∀ k < B.length, ∀ k' < k, ∀ j < B.getD k 0, j < B.getD k' 0 →
      (F.getD k []).getD j 0 ≠ (F.getD k' []).getD j 0) :
    IsLatin ((hi ++ B : List ℕ) : Multiset ℕ) := by
  classical
  set m : Multiset ℕ := ((hi ++ B : List ℕ) : Multiset ℕ) with hm
  have hdec : (hi ++ B).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨hhi.imp le_of_lt, hB, ?_⟩
    intro x hx y hy
    have := hK x hx
    have := hBK y hy
    omega
  have hrow : sortedParts m = hi ++ B := by
    rw [hm]; exact sortedParts_coe_eq hdec
  have hlen_hi : ∀ i, i < hi.length → rowLen m i = hi.getD i 0 := by
    intro i hi'
    rw [rowLen, hrow, List.getD_append _ _ 0 i hi']
  have hlen_lo : ∀ i, hi.length ≤ i → rowLen m i = B.getD (i - hi.length) 0 := by
    intro i hi'
    rw [rowLen, hrow, List.getD_append_right _ _ 0 i hi']
  have hmem : ∀ i, i < hi.length → hi.getD i 0 ∈ hi := by
    intro i hi'
    rw [List.getD_eq_getElem (l := hi) (d := 0) hi']
    exact List.getElem_mem hi'
  have hinj : ∀ i i', i < hi.length → i' < hi.length → hi.getD i 0 = hi.getD i' 0 → i = i' := by
    intro i i' h1 h2 h
    rw [List.getD_eq_getElem (l := hi) (d := 0) h1, List.getD_eq_getElem (l := hi) (d := 0) h2] at h
    have hnd : hi.Nodup := hhi.imp (fun h => by omega)
    exact (hnd.getElem_inj_iff).mp h
  have hlo_len : ∀ k, B.length ≤ k → B.getD k 0 = 0 := by
    intro k hk
    rw [List.getD_eq_default _ _ hk]
  refine ⟨fun i j => if i < hi.length then hi.getD i 0 - j
    else (F.getD (i - hi.length) []).getD j 0, ?_, ?_⟩
  · intro i
    by_cases hi' : i < hi.length
    · rw [hlen_hi i hi']
      refine ⟨?_, ?_⟩
      · intro j hj
        simp only [hi', if_true, Finset.mem_Icc]
        omega
      · intro j hj j' hj' h
        simp only [hi', if_true] at h
        simp only [Set.mem_Iio] at hj hj'
        omega
    · have hge : hi.length ≤ i := by omega
      rw [hlen_lo i hge]
      by_cases hk : i - hi.length < B.length
      · refine ⟨?_, ?_⟩
        · intro j hj
          simp only [hi', if_false, Finset.mem_Icc]
          have := h1 (i - hi.length) hk j hj
          omega
        · intro j hj j' hj' h
          simp only [hi', if_false] at h
          exact h2 (i - hi.length) hk j hj j' hj' h
      · rw [hlo_len _ (by omega)]
        refine ⟨fun j hj => absurd hj (by omega), ?_⟩
        intro j hj
        simp at hj
  · intro i i' j hne hj hj'
    by_cases hi1 : i < hi.length <;> by_cases hi2 : i' < hi.length
    · simp only [hi1, hi2, if_true]
      rw [hlen_hi i hi1] at hj
      rw [hlen_hi i' hi2] at hj'
      intro h
      apply hne
      apply hinj i i' hi1 hi2
      omega
    · simp only [hi1, hi2, if_true, if_false]
      rw [hlen_hi i hi1] at hj
      have hge : hi.length ≤ i' := by omega
      rw [hlen_lo i' hge] at hj'
      have hk : i' - hi.length < B.length := by
        by_contra hk
        rw [hlo_len _ (by omega)] at hj'
        omega
      have e1 := h1 (i' - hi.length) hk j hj'
      have e2 := hK _ (hmem i hi1)
      omega
    · simp only [hi1, hi2, if_true, if_false]
      rw [hlen_hi i' hi2] at hj'
      have hge : hi.length ≤ i := by omega
      rw [hlen_lo i hge] at hj
      have hk : i - hi.length < B.length := by
        by_contra hk
        rw [hlo_len _ (by omega)] at hj
        omega
      have e1 := h1 (i - hi.length) hk j hj
      have e2 := hK _ (hmem i' hi2)
      omega
    · simp only [hi1, hi2, if_false]
      have hge : hi.length ≤ i := by omega
      have hge' : hi.length ≤ i' := by omega
      rw [hlen_lo i hge] at hj
      rw [hlen_lo i' hge'] at hj'
      have hk : i - hi.length < B.length := by
        by_contra hk
        rw [hlo_len _ (by omega)] at hj
        omega
      have hk' : i' - hi.length < B.length := by
        by_contra hk
        rw [hlo_len _ (by omega)] at hj'
        omega
      rcases Nat.lt_or_gt_of_ne (show i - hi.length ≠ i' - hi.length by omega) with h | h
      · exact (h3 _ hk' _ h j hj' hj).symm
      · exact h3 _ hk _ h j hj hj'

/-- If the parts up to `K` are exactly the list `B` (with multiplicity) and every part above `K`
is simple, a filling of `B` with cell sums at most `K` makes the partition Latin. -/
theorem finish {n : ℕ} (lam : Nat.Partition n) (K : ℕ) (B : List ℕ) (F : List (List ℕ))
    (hrest : ∀ d, K < d → lam.parts.count d ≤ 1)
    (hcount : ∀ d, d ≤ K → lam.parts.count d = B.count d)
    (hBK : ∀ d ∈ B, d ≤ K) (hB : B.Pairwise (· ≥ ·))
    (h1 : ∀ k < B.length, ∀ j < B.getD k 0,
      1 ≤ (F.getD k []).getD j 0 ∧ (F.getD k []).getD j 0 ≤ B.getD k 0 ∧
        (F.getD k []).getD j 0 + j ≤ K)
    (h2 : ∀ k < B.length, ∀ j < B.getD k 0, ∀ j' < B.getD k 0,
      (F.getD k []).getD j 0 = (F.getD k []).getD j' 0 → j = j')
    (h3 : ∀ k < B.length, ∀ k' < k, ∀ j < B.getD k 0, j < B.getD k' 0 →
      (F.getD k []).getD j 0 ≠ (F.getD k' []).getD j 0) :
    IsLatin lam.parts := by
  classical
  set s := sortedParts lam.parts with hsdef
  have hs : s.Pairwise (· ≥ ·) := Multiset.pairwise_sort lam.parts (· ≥ ·)
  have hcs : ∀ d, s.count d = lam.parts.count d := fun d => count_sortedParts lam.parts d
  set hi := s.filter (fun d => decide (K < d)) with hhidef
  have hcount_hi : ∀ d, hi.count d = if K < d then lam.parts.count d else 0 := by
    intro d
    by_cases h : K < d
    · rw [if_pos h, hhidef, List.count_filter (by simpa using h), hcs]
    · rw [if_neg h]
      exact List.count_eq_zero.mpr (fun hd => h (by simpa using (List.mem_filter.mp hd).2))
  have hnd : hi.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro d
    rw [hcount_hi]
    split_ifs with h
    · exact hrest d h
    · omega
  have hhi : hi.Pairwise (· > ·) :=
    ((hs.filter _).and (List.nodup_iff_pairwise_ne.mp hnd)).imp (fun h => by dsimp at h; omega)
  have hK : ∀ d ∈ hi, K < d := by
    intro d hd
    simpa using (List.mem_filter.mp hd).2
  have heq : lam.parts = ((hi ++ B : List ℕ) : Multiset ℕ) := by
    ext d
    rw [Multiset.coe_count, List.count_append, hcount_hi]
    by_cases h : K < d
    · have : B.count d = 0 := List.count_eq_zero.mpr (fun hd => by have := hBK d hd; omega)
      simp [h, this]
    · simp [h, hcount d (by omega)]
  rw [heq]
  exact latin_block hi B F K hhi hK hB hBK h1 h2 h3

/-- A sublist of the parts, given as a list, whose dominance fails at some prefix contradicts
wideness. -/
theorem not_wide_of {n : ℕ} (lam : Nat.Partition n) (l : List ℕ) (k : ℕ)
    (hl : ∀ x, l.count x ≤ lam.parts.count x) (hpw : l.Pairwise (· ≥ ·))
    (hbad : (l.take k).sum <
      (((List.range (l.foldr max 0)).map (fun j => l.countP (fun p => j < p))).take k).sum)
    (hw : IsWide lam.parts) : False := by
  have hd := hw _ (sub_le lam l hl) k
  rw [conjugate_coe, sortedParts_coe_eq hpw] at hd
  omega

/-- The case `a = 3`. -/
theorem case_a3 (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 3 = 2)
    (hrest : ∀ b ≠ 3, lam.parts.count b ≤ 1)
    (hnf : ∀ v, 1 ≤ v → v < 3 → v ∈ lam.parts ∨ v + 3 ∈ lam.parts)
    (h1 : 1 ∈ lam.parts) (hw : IsWide lam.parts) : IsLatin lam.parts := by
  have h2 : 2 ∉ lam.parts := two_not_mem lam ha h1 hw
  have h5 : 5 ∈ lam.parts := by
    rcases hnf 2 (by norm_num) (by norm_num) with h | h
    · exact absurd h h2
    · simpa using h
  have h4 : 4 ∉ lam.parts := four_not_mem lam ha h1 h5 hw
  obtain ⟨hi, lo, hm, hhi, hlo, hhi_gt, hlo_lt, hlo_pos⟩ :=
    decompose_unique_double lam.parts 3 (fun p hp => lam.parts_pos hp) ha hrest
  have hmem : ∀ d, d ∈ hi ∨ d ∈ lo → d ∈ lam.parts := by
    intro d hd
    rw [hm]
    simp only [Multiset.mem_coe, List.mem_append, List.mem_cons]
    tauto
  have hlo1 : ∀ d ∈ lo, d = 1 := by
    intro d hd
    have := hlo_lt d hd
    have := hlo_pos d hd
    have hne : d ≠ 2 := fun h => h2 (h ▸ hmem d (Or.inr hd))
    omega
  have h1lo : 1 ∈ lo := by
    have : 1 ∈ (↑(hi ++ 3 :: 3 :: lo) : Multiset ℕ) := hm ▸ h1
    simp only [Multiset.mem_coe, List.mem_append, List.mem_cons] at this
    rcases this with h | h | h | h
    · have := hhi_gt 1 h; omega
    · omega
    · omega
    · exact h
  have hlo_eq : lo = [1] := by
    match lo, hlo, hlo1, h1lo with
    | [], _, _, h => simp at h
    | [x], _, h, _ => simp [h x (by simp)]
    | x :: y :: t, hp, h, _ =>
      have hx := h x (by simp)
      have hy := h y (by simp)
      have := List.rel_of_pairwise_cons hp (List.mem_cons_self)
      omega
  have hhi5 : ∀ d ∈ hi, 5 ≤ d := by
    intro d hd
    have := hhi_gt d hd
    have hne : d ≠ 4 := fun h => h4 (h ▸ hmem d (Or.inl hd))
    omega
  rw [hm, hlo_eq]
  exact latin_a3 hi hhi hhi5

/-- The case `a = 4`, except the consecutive chain `1, 4, 4, 5, 6, 7, 8, …` (residual `H1`). -/
theorem case_a4 (h₁ : H1) (n : ℕ) (lam : Nat.Partition n)
    (ha : lam.parts.count 4 = 2)
    (hrest : ∀ b ≠ 4, lam.parts.count b ≤ 1)
    (hsmall : ∃ b ∈ lam.parts, b < 4) (hbig : ∃ b ∈ lam.parts, 4 < b)
    (hnf : ∀ v, 1 ≤ v → v < 4 → v ∈ lam.parts ∨ v + 4 ∈ lam.parts)
    (m1 : 1 ∈ lam.parts) (hw : IsWide lam.parts) : IsLatin lam.parts := by
  have m4 : 4 ∈ lam.parts := Multiset.count_pos.mp (by omega)
  have h23 : ¬ (2 ∈ lam.parts ∧ 3 ∈ lam.parts) := by
    rintro ⟨m2, m3⟩
    exfalso
    refine not_wide_of lam [4, 4, 3, 2, 1] 1 ?_ (by decide) (by decide) hw
    intro x
    by_cases e4 : x = 4
    · subst e4; rw [ha]; decide
    by_cases e3 : x = 3
    · subst e3; have := one_le_count m3; exact le_trans (by decide) this
    by_cases e2 : x = 2
    · subst e2; have := one_le_count m2; exact le_trans (by decide) this
    by_cases e1 : x = 1
    · subst e1; have := one_le_count m1; exact le_trans (by decide) this
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  by_cases m2 : 2 ∈ lam.parts
  · have n3 : 3 ∉ lam.parts := fun h => h23 ⟨m2, h⟩
    have m7 : 7 ∈ lam.parts := by
      rcases hnf 3 (by norm_num) (by norm_num) with h | h
      · exact absurd h n3
      · simpa using h
    by_cases m5 : 5 ∈ lam.parts <;> by_cases m6 : 6 ∈ lam.parts
    · -- 5 and 6: not wide
      exfalso
      refine not_wide_of lam [7, 6, 5, 4, 4, 2, 1] 4 ?_ (by decide) (by decide) hw
      intro x
      by_cases e7 : x = 7
      · subst e7; have := one_le_count m7; exact le_trans (by decide) this
      by_cases e6 : x = 6
      · subst e6; have := one_le_count m6; exact le_trans (by decide) this
      by_cases e5 : x = 5
      · subst e5; have := one_le_count m5; exact le_trans (by decide) this
      by_cases e4 : x = 4
      · subst e4; rw [ha]; decide
      by_cases e2 : x = 2
      · subst e2; have := one_le_count m2; exact le_trans (by decide) this
      by_cases e1 : x = 1
      · subst e1; have := one_le_count m1; exact le_trans (by decide) this
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    · -- 5, no 6
      have n6 := m6
      refine finish lam 7 [7, 5, 4, 4, 2, 1] [[7, 6, 5, 4, 3, 2, 1], [5, 4, 2, 3, 1], [4, 3, 1, 2], [3, 2, 4, 1], [2, 1], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
      intro d hd
      interval_cases d
      · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
      · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
      · rw [le_antisymm (hrest 2 (by omega)) (one_le_count m2)]; decide
      · rw [Multiset.count_eq_zero.mpr n3]; decide
      · rw [ha]; decide
      · rw [le_antisymm (hrest 5 (by omega)) (one_le_count m5)]; decide
      · rw [Multiset.count_eq_zero.mpr n6]; decide
      · rw [le_antisymm (hrest 7 (by omega)) (one_le_count m7)]; decide
    · -- 6, no 5
      have n5 := m5
      refine finish lam 7 [7, 6, 4, 4, 2, 1] [[7, 6, 5, 4, 3, 2, 1], [6, 5, 4, 3, 2, 1], [4, 3, 2, 1], [3, 4, 1, 2], [2, 1], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
      intro d hd
      interval_cases d
      · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
      · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
      · rw [le_antisymm (hrest 2 (by omega)) (one_le_count m2)]; decide
      · rw [Multiset.count_eq_zero.mpr n3]; decide
      · rw [ha]; decide
      · rw [Multiset.count_eq_zero.mpr n5]; decide
      · rw [le_antisymm (hrest 6 (by omega)) (one_le_count m6)]; decide
      · rw [le_antisymm (hrest 7 (by omega)) (one_le_count m7)]; decide
    · -- neither
      have n5 := m5
      have n6 := m6
      refine finish lam 7 [7, 4, 4, 2, 1] [[7, 6, 5, 4, 3, 2, 1], [4, 3, 2, 1], [3, 4, 1, 2], [2, 1], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
      intro d hd
      interval_cases d
      · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
      · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
      · rw [le_antisymm (hrest 2 (by omega)) (one_le_count m2)]; decide
      · rw [Multiset.count_eq_zero.mpr n3]; decide
      · rw [ha]; decide
      · rw [Multiset.count_eq_zero.mpr n5]; decide
      · rw [Multiset.count_eq_zero.mpr n6]; decide
      · rw [le_antisymm (hrest 7 (by omega)) (one_le_count m7)]; decide
  · have n2 := m2
    have m6 : 6 ∈ lam.parts := by
      rcases hnf 2 (by norm_num) (by norm_num) with h | h
      · exact absurd h n2
      · simpa using h
    by_cases m3 : 3 ∈ lam.parts
    · by_cases m5 : 5 ∈ lam.parts
      · -- 5 with 3: not wide
        exfalso
        refine not_wide_of lam [6, 5, 4, 4, 3, 1] 3 ?_ (by decide) (by decide) hw
        intro x
        by_cases e6 : x = 6
        · subst e6; have := one_le_count m6; exact le_trans (by decide) this
        by_cases e5 : x = 5
        · subst e5; have := one_le_count m5; exact le_trans (by decide) this
        by_cases e4 : x = 4
        · subst e4; rw [ha]; decide
        by_cases e3 : x = 3
        · subst e3; have := one_le_count m3; exact le_trans (by decide) this
        by_cases e1 : x = 1
        · subst e1; have := one_le_count m1; exact le_trans (by decide) this
        simp only [List.count_cons, List.count_nil, beq_iff_eq]
        split_ifs <;> omega
      have n5 := m5
      by_cases m7 : 7 ∈ lam.parts
      ·
        refine finish lam 7 [7, 6, 4, 4, 3, 1] [[7, 6, 5, 4, 3, 2, 1], [6, 5, 4, 3, 2, 1], [4, 3, 2, 1], [3, 4, 1, 2], [2, 1, 3], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
        intro d hd
        interval_cases d
        · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
        · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
        · rw [Multiset.count_eq_zero.mpr n2]; decide
        · rw [le_antisymm (hrest 3 (by omega)) (one_le_count m3)]; decide
        · rw [ha]; decide
        · rw [Multiset.count_eq_zero.mpr n5]; decide
        · rw [le_antisymm (hrest 6 (by omega)) (one_le_count m6)]; decide
        · rw [le_antisymm (hrest 7 (by omega)) (one_le_count m7)]; decide
      · have n7 := m7
        refine finish lam 7 [6, 4, 4, 3, 1] [[6, 5, 4, 3, 2, 1], [4, 3, 2, 1], [3, 4, 1, 2], [2, 1, 3], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
        intro d hd
        interval_cases d
        · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
        · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
        · rw [Multiset.count_eq_zero.mpr n2]; decide
        · rw [le_antisymm (hrest 3 (by omega)) (one_le_count m3)]; decide
        · rw [ha]; decide
        · rw [Multiset.count_eq_zero.mpr n5]; decide
        · rw [le_antisymm (hrest 6 (by omega)) (one_le_count m6)]; decide
        · rw [Multiset.count_eq_zero.mpr n7]; decide
    · have n3 := m3
      have m7 : 7 ∈ lam.parts := by
        rcases hnf 3 (by norm_num) (by norm_num) with h | h
        · exact absurd h n3
        · simpa using h
      by_cases m5 : 5 ∈ lam.parts
      · by_cases m8 : 8 ∈ lam.parts
        · exact h₁ n lam 4 rfl ha hrest hsmall hbig hnf m1 hw n2 n3 m5 m8
        · have n8 := m8
          refine finish lam 8 [7, 6, 5, 4, 4, 1] [[7, 6, 5, 4, 3, 2, 1], [6, 5, 4, 3, 2, 1], [3, 1, 2, 5, 4], [4, 3, 1, 2], [2, 4, 3, 1], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
          intro d hd
          interval_cases d
          · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
          · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
          · rw [Multiset.count_eq_zero.mpr n2]; decide
          · rw [Multiset.count_eq_zero.mpr n3]; decide
          · rw [ha]; decide
          · rw [le_antisymm (hrest 5 (by omega)) (one_le_count m5)]; decide
          · rw [le_antisymm (hrest 6 (by omega)) (one_le_count m6)]; decide
          · rw [le_antisymm (hrest 7 (by omega)) (one_le_count m7)]; decide
          · rw [Multiset.count_eq_zero.mpr n8]; decide
      · have n5 := m5
        refine finish lam 7 [7, 6, 4, 4, 1] [[7, 6, 5, 4, 3, 2, 1], [6, 5, 4, 3, 2, 1], [4, 3, 2, 1], [3, 4, 1, 2], [1]] (fun d hd => hrest d (by omega)) ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
        intro d hd
        interval_cases d
        · rw [Multiset.count_eq_zero.mpr (fun h => absurd (lam.parts_pos h) (by omega))]; decide
        · rw [le_antisymm (hrest 1 (by omega)) (one_le_count m1)]; decide
        · rw [Multiset.count_eq_zero.mpr n2]; decide
        · rw [Multiset.count_eq_zero.mpr n3]; decide
        · rw [ha]; decide
        · rw [Multiset.count_eq_zero.mpr n5]; decide
        · rw [le_antisymm (hrest 6 (by omega)) (one_le_count m6)]; decide
        · rw [le_antisymm (hrest 7 (by omega)) (one_le_count m7)]; decide

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2_H2_R1.H1 := by
  intro h₁ h₂ n lam a ha hrest hsmall hbig hnf h1 hw
  obtain ⟨b, hb, hba⟩ := hsmall
  have hb0 : 0 < b := lam.parts_pos hb
  have ha2 : 2 ≤ a := by omega
  rcases (show a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a by omega) with rfl | rfl | rfl | h5
  · exact (a2_impossible lam ha h1 hw).elim
  · exact case_a3 n lam ha hrest hnf h1 hw
  · exact case_a4 h₁ n lam ha hrest ⟨b, hb, hba⟩ hbig hnf h1 hw
  · exact h₂ n lam a h5 ha hrest ⟨b, hb, hba⟩ hbig hnf h1 hw

end OMA.R_opg_wide_partition_conjecture_R2_H2_R1_H1_R1
