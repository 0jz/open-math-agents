import OMAStatements.S_mo_440333
import Mathlib.Tactic

namespace OMA.P_mo_440333

open OMA.S_mo_440333

private def f0 : ℕ → ℝ := fun n => if n = 1 then 1 else 0

private lemma support_f0_finite : (Function.support f0).Finite := by
  refine (Set.finite_singleton 1).subset ?_
  intro n hn
  simp [Function.mem_support, f0] at hn ⊢
  exact hn

private lemma H_f0 (s : ℕ) : H f0 s = if s ≤ 1 then 1 else 0 := by
  unfold H
  by_cases hs : s ≤ 1
  · rw [if_pos hs]
    rw [tsum_eq_single (1 - s)]
    · simp [f0, Nat.add_sub_of_le hs]
    · intro n hn
      simp only [f0, ite_eq_right_iff, one_ne_zero, imp_false]
      omega
  · rw [if_neg hs]
    have h0 : (fun n => f0 (s + n)) = fun _ => (0 : ℝ) := by
      ext n
      simp only [f0, ite_eq_right_iff, one_ne_zero, imp_false]
      omega
    rw [h0, tsum_zero]

private lemma H2_f0 (s : ℕ) : H^[2] f0 s = if s = 0 then 2 else if s = 1 then 1 else 0 := by
  change ∑' n : ℕ, H f0 (s + n) = _
  simp_rw [H_f0]
  by_cases hs0 : s = 0
  · subst hs0
    rw [if_pos rfl, tsum_eq_sum (s := {0, 1})]
    · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      norm_num
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [if_neg (by omega)]
  · rw [if_neg hs0]
    by_cases hs1 : s = 1
    · subst hs1
      rw [if_pos rfl, tsum_eq_single 0]
      · norm_num
      · intro n hn
        rw [if_neg (by omega)]
    · rw [if_neg hs1]
      have h0 : (fun n => if s + n ≤ 1 then (1 : ℝ) else 0) = fun _ => 0 := by
        ext n
        rw [if_neg (by omega)]
      rw [h0, tsum_zero]

private lemma H3_f0_zero : H^[3] f0 0 = 3 := by
  change ∑' n : ℕ, H^[2] f0 (0 + n) = 3
  simp_rw [Nat.zero_add, H2_f0]
  rw [tsum_eq_sum (s := {0, 1})]
  · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    norm_num
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [if_neg hn.1, if_neg hn.2]

theorem solution :
    ¬ (∀ f : ℕ → ℝ, (Function.support f).Finite → ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ,
        H^[k] f s = ∑' n : ℕ, ((n + 1).choose (k - 1) : ℝ) * f (s + n)) ∧
      ¬ (∀ f : ℕ → ℝ, (Function.support f).Finite →
        ∑' n : ℕ, (n : ℝ) ^ 2 * f n = 2 * H^[3] f 0 - H^[2] f 0 + H f 0) := by
  constructor
  · intro hA
    have h := hA f0 support_f0_finite 3 (by norm_num) 0
    rw [H3_f0_zero] at h
    have hrhs : (∑' n : ℕ, ((n + 1).choose (3 - 1) : ℝ) * f0 (0 + n)) = 1 := by
      rw [tsum_eq_single 1]
      · norm_num [f0]
      · intro n hn
        simp [f0, hn]
    rw [hrhs] at h
    norm_num at h
  · intro hB
    have h := hB f0 support_f0_finite
    have hlhs : (∑' n : ℕ, (n : ℝ) ^ 2 * f0 n) = 1 := by
      rw [tsum_eq_single 1]
      · simp [f0]
      · intro n hn
        simp [f0, hn]
    rw [hlhs, H3_f0_zero, H2_f0, H_f0] at h
    norm_num at h

end OMA.P_mo_440333

theorem OMA.solution : type_of% @OMA.S_mo_440333.main := OMA.P_mo_440333.solution
