import OMAStatements.S_arxiv_2208_01175
import Mathlib

namespace OMA.W295Path

open OMA.S_arxiv_2208_01175

theorem a_big (n k : ℕ) (h : n < k) : a n k = 0 := by
  unfold a
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs hP
  have := Finset.card_le_card (Finset.mem_powerset.mp hs)
  rw [Finset.card_range] at this
  omega

theorem a_zero (n : ℕ) : a n 0 = 1 := by
  unfold a
  rw [Finset.card_eq_one]
  refine ⟨∅, ?_⟩
  ext s
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_zero,
    Finset.mem_singleton]
  constructor
  · rintro ⟨_, h, _⟩
    exact h
  · rintro rfl
    simp

theorem a_rec (n k : ℕ) : a (n + 2) (k + 1) = a (n + 1) (k + 1) + a n k := by
  unfold a
  have hr : Finset.range (n + 2) = insert (n + 1) (Finset.range (n + 1)) :=
    Finset.range_add_one
  rw [hr, Finset.powerset_insert, Finset.filter_union, Finset.card_union_of_disjoint]
  · congr 1
    refine Finset.card_bij' (fun s _ => s.erase (n + 1)) (fun t _ => insert (n + 1) t)
      ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset] at hs
      obtain ⟨⟨t, ht, rfl⟩, hc, hi⟩ := hs
      have hnt : n + 1 ∉ t := fun h => by
        have := Finset.mem_range.mp (ht h)
        omega
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_erase, Finset.mem_insert] at hx
        rcases hx with ⟨hx1, hx2 | hx2⟩
        · exact absurd hx2 hx1
        · have h1 := Finset.mem_range.mp (ht hx2)
          rw [Finset.mem_range]
          rcases Nat.lt_or_ge x n with h | h
          · exact h
          · have hxn : x = n := by omega
            subst hxn
            exact absurd (Finset.mem_insert_self _ _) (hi x (Finset.mem_insert_of_mem hx2))
      · rw [Finset.card_erase_of_mem (Finset.mem_insert_self _ _), hc]
        rfl
      · intro i hi1 hi2
        exact hi i (Finset.mem_of_mem_erase hi1) (Finset.mem_of_mem_erase hi2)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_powerset] at ht
      obtain ⟨ht, hc, hi⟩ := ht
      have hnt : n + 1 ∉ t := fun h => by
        have := Finset.mem_range.mp (ht h)
        omega
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
      refine ⟨⟨t, fun x hx => ?_, rfl⟩, ?_, ?_⟩
      · have := Finset.mem_range.mp (ht hx)
        rw [Finset.mem_range]
        omega
      · rw [Finset.card_insert_of_notMem hnt, hc]
      · intro i hi1 hi2
        rw [Finset.mem_insert] at hi1 hi2
        rcases hi1 with h1 | h1
        · rcases hi2 with h2 | h2
          · omega
          · have := Finset.mem_range.mp (ht h2)
            omega
        · have h1' := Finset.mem_range.mp (ht h1)
          rcases hi2 with h2 | h2
          · omega
          · exact hi i h1 h2
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_image] at hs
      obtain ⟨⟨t, _, rfl⟩, _⟩ := hs
      exact Finset.insert_erase (Finset.mem_insert_self _ _)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_powerset] at ht
      have hnt : n + 1 ∉ t := fun h => by
        have := Finset.mem_range.mp (ht.1 h)
        omega
      exact Finset.erase_insert hnt
  · rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset] at hs1 hs2
    obtain ⟨⟨t, _, rfl⟩, _⟩ := hs2
    have := Finset.mem_range.mp (hs1.1 (Finset.mem_insert_self _ _))
    omega

variable {K : Type} [Field K]

noncomputable def f (q : K) (n k : ℕ) : K := (a n k : K) * (q - 1) ^ ((n : ℤ) - 2 * k) * q ^ k

theorem R_eq (q : K) (n N : ℕ) (h : n + 1 ≤ N) : R n q = ∑ k ∈ Finset.range N, f q n k := by
  unfold R
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    rw [Finset.mem_range] at hx
    rw [a_big n x (by omega)]
    simp

theorem f_zero (q : K) (hq : q ≠ 1) (n : ℕ) : f q (n + 2) 0 = (q - 1) * f q (n + 1) 0 := by
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  unfold f
  rw [a_zero, a_zero]
  have e : (((n + 2 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) = (((n + 1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) + 1 := by
    push_cast; ring
  rw [e, zpow_add_one₀ hq1]
  ring

theorem f_succ (q : K) (hq : q ≠ 1) (n k : ℕ) :
    f q (n + 2) (k + 1) = (q - 1) * f q (n + 1) (k + 1) + q * f q n k := by
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  unfold f
  rw [a_rec]
  have e1 : (((n + 2 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) = (n : ℤ) - 2 * (k : ℤ) := by
    push_cast; ring
  have e2 : (((n + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) = ((n : ℤ) - 2 * (k : ℤ)) - 1 := by
    push_cast; ring
  rw [e1, e2, zpow_sub_one₀ hq1]
  push_cast
  field_simp
  ring

theorem R_rec (q : K) (hq : q ≠ 1) (n : ℕ) :
    R (n + 2) q = (q - 1) * R (n + 1) q + q * R n q := by
  rw [R_eq q (n + 2) (n + 3) le_rfl, R_eq q (n + 1) (n + 3) (by omega),
    R_eq q n (n + 2) (by omega)]
  have hA : ∑ k ∈ Finset.range (n + 3), f q (n + 2) k =
      ∑ k ∈ Finset.range (n + 2), f q (n + 2) (k + 1) + f q (n + 2) 0 :=
    Finset.sum_range_succ' _ _
  have hB : ∑ k ∈ Finset.range (n + 3), f q (n + 1) k =
      ∑ k ∈ Finset.range (n + 2), f q (n + 1) (k + 1) + f q (n + 1) 0 :=
    Finset.sum_range_succ' _ _
  rw [hA, hB, mul_add, Finset.mul_sum, Finset.mul_sum, f_zero q hq]
  rw [Finset.sum_congr rfl (fun k _ => f_succ q hq n k), Finset.sum_add_distrib]
  ring

theorem R_zero (q : K) : R 0 q = 1 := by
  unfold R
  simp [a_zero]

theorem a_one_one : a 1 1 = 1 := by decide

theorem R_one (q : K) (hq : q ≠ 1) : (q - 1) * R 1 q = 1 - q + q ^ 2 := by
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  unfold R
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a_zero, a_one_one]
  push_cast
  norm_num
  field_simp
  ring

theorem So_eq (q : K) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 3), (-q) ^ j =
      ∑ j ∈ Finset.range (m + 2), q ^ (2 * j) - q * ∑ j ∈ Finset.range (m + 1), q ^ (2 * j) := by
  induction m with
  | zero =>
    simp [Finset.sum_range_succ]
    ring
  | succ m ih =>
    rw [show 2 * (m + 1) + 3 = 2 * m + 3 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ _ (m + 2), Finset.sum_range_succ _ (m + 1)]
    have h1 : (-q) ^ (2 * m + 3) = -(q ^ (2 * (m + 1)) * q) := by
      rw [show 2 * m + 3 = 2 * (m + 1) + 1 by ring, pow_succ, Even.neg_pow ⟨m + 1, by ring⟩]
      ring
    have h2 : (-q) ^ (2 * m + 3 + 1) = q ^ (2 * (m + 2)) := by
      rw [show 2 * m + 3 + 1 = 2 * (m + 2) by ring, Even.neg_pow ⟨m + 2, by ring⟩]
    rw [h1, h2]
    ring

theorem both (q : K) (hq : q ≠ 1) (m : ℕ) :
    R (2 * m) q = ∑ j ∈ Finset.range (m + 1), q ^ (2 * j) ∧
      (q - 1) * R (2 * m + 1) q = ∑ j ∈ Finset.range (2 * m + 3), (-q) ^ j := by
  induction m with
  | zero =>
    refine ⟨by simp [R_zero], ?_⟩
    rw [R_one q hq]
    simp [Finset.sum_range_succ]
    ring
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [So_eq] at h2
    have e1 : R (2 * (m + 1)) q = ∑ j ∈ Finset.range (m + 1 + 1), q ^ (2 * j) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, R_rec q hq, h2, h1]
      ring
    refine ⟨e1, ?_⟩
    rw [So_eq, show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, R_rec q hq,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, e1]
    rw [Finset.sum_range_succ _ (m + 2), Finset.sum_range_succ _ (m + 1)] at *
    linear_combination (q) * h2 + (q - 1) * (q - 1) * h1 * 0

end OMA.W295Path

open OMA.W295Path in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_01175.main := by
  intro K _ q hq n
  refine ⟨fun ⟨m, hm⟩ => ?_, fun ⟨m, hm⟩ => ?_⟩
  · subst hm
    rw [show m + m = 2 * m by ring, show 2 * m / 2 = m by omega]
    exact (both q hq m).1
  · subst hm
    rw [show 2 * m + 1 + 2 = 2 * m + 3 by ring]
    exact (both q hq m).2
