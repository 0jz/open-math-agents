import OMAStatements.S_mo_434018
import Mathlib

open ArithmeticFunction Finset

private lemma floors (N : ℕ) : ∑ n ∈ Icc 1 N, (moebius n : ℤ) * (N / n : ℕ) = if N = 0 then 0 else 1 := by
  induction N with
  | zero => simp
  | succ k ih =>
    have h : ∀ n ∈ Icc 1 (k+1), ((k+1)/n : ℕ) = k/n + if n ∣ k+1 then 1 else 0 := fun _ _ => Nat.succ_div
    rw [sum_congr rfl (fun n hn => congrArg (fun a : ℕ => (moebius n : ℤ) * a) (h n hn))]
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, ← sum_filter]
    have he : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by ext i; simp; omega
    have hd : (Icc 1 (k+1)).filter (fun n => n ∣ k+1) = (k+1).divisors := by
      ext i
      simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.succ_ne_zero, ne_eq, not_false_eq_true, and_true]
      exact ⟨And.right, fun hi => ⟨⟨Nat.pos_of_dvd_of_pos hi (by omega), Nat.le_of_dvd (by omega) hi⟩, hi⟩⟩
    rw [hd, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply, he, sum_insert (by simp), Nat.div_eq_of_lt (by omega : k < k+1), ih]
    by_cases hk : k = 0 <;> simp [hk]

private lemma err (N n : ℕ) (hn : 1 ≤ n) : |((moebius n : ℤ) : ℝ) * ((N : ℝ)/n - (N/n : ℕ))| ≤ if n = 1 then 0 else 1 := by
  split_ifs with h
  · subst n; simp
  · rw [abs_mul]
    apply mul_le_one₀
    · exact_mod_cast (@abs_moebius_le_one n)
    · exact abs_nonneg _
    · have hp : (0:ℝ) < n := by exact_mod_cast hn
      have ha : ((N/n : ℕ):ℝ) * n ≤ N := by exact_mod_cast Nat.div_mul_le_self N n
      have hb : (N:ℝ) < n * (((N/n : ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ N hn
      rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hp).mpr ha)), sub_le_iff_le_add, div_le_iff₀ hp]
      nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_434018.main := by
  intro N hN
  have hf := floors N
  rw [if_neg (by omega)] at hf
  refine ⟨hf, ?_⟩
  have hf' := congrArg (fun z : ℤ => (z:ℝ)) hf
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] at hf'
  have he := calc
    |∑ n ∈ Icc 1 N, ((moebius n : ℤ):ℝ) * ((N:ℝ)/n - (N/n : ℕ))| ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 N, (if n = 1 then (0:ℝ) else 1) := sum_le_sum fun n hn => err N n (mem_Icc.mp hn).1
  have hc : ∑ n ∈ Icc 1 N, (if n = 1 then (0:ℝ) else 1) = (N:ℝ)-1 := by
    have hh (n : ℕ) : (if n = 1 then (0:ℝ) else 1) = 1 - (if n = 1 then 1 else 0) := by split <;> simp_all
    simp_rw [hh, sum_sub_distrib]
    simp [Nat.card_Icc, hN]
  simp_rw [mul_sub, sum_sub_distrib, hf', show ∀ a b : ℝ, a * ((N:ℝ)/b) = a/b * N by intros; ring, ← sum_mul, hc] at he
  rw [abs_le] at he ⊢
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  constructor
  · apply (mul_le_mul_iff_left₀ hp).mp
    linarith [he.1]
  · apply (mul_le_mul_iff_left₀ hp).mp
    linarith [he.2]
