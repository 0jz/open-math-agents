import OMAStatements.S_arxiv_1911_03190
import Mathlib

open Real Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_03190.main := by
  intro N hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hN0 : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsub : ∀ k ∈ Icc 1 (M + 1 - 1), (((M + 1 - k : ℕ) : ℝ)) = ((M + 1 : ℕ) : ℝ) - k := by
    intro k hk
    simp only [mem_Icc] at hk
    rw [Nat.cast_sub (by omega)]
  have hsin : ∀ k : ℕ, k ≤ M + 1 →
      sin (((M + 1 - k : ℕ) : ℝ) * π / ((M + 1 : ℕ) : ℝ)) = sin (k * π / ((M + 1 : ℕ) : ℝ)) := by
    intro k hk
    rw [Nat.cast_sub hk]
    have : (((M + 1 : ℕ) : ℝ) - k) * π / ((M + 1 : ℕ) : ℝ) = π - k * π / ((M + 1 : ℕ) : ℝ) := by
      field_simp
    rw [this, Real.sin_pi_sub]
  constructor
  · refine Finset.sum_nbij' (fun p => p.1) (fun k => (k, M + 1 - k)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, coe_filter, Set.mem_setOf_eq, mem_filter, mem_product, mem_Icc] at hp
      simp only [Finset.mem_coe, coe_Icc, Set.mem_Icc, mem_Icc]
      omega
    · intro k hk
      simp only [Finset.mem_coe, coe_Icc, Set.mem_Icc, mem_Icc] at hk
      simp only [Finset.mem_coe, coe_filter, Set.mem_setOf_eq, mem_filter, mem_product, mem_Icc]
      omega
    · intro p hp
      simp only [Finset.mem_coe, coe_filter, Set.mem_setOf_eq, mem_filter, mem_product, mem_Icc] at hp
      ext
      · rfl
      · show M + 1 - p.1 = p.2
        omega
    · intro k hk
      rfl
    · intro p hp
      simp only [mem_filter, mem_product, mem_Icc] at hp
      have h2 : p.2 = M + 1 - p.1 := by omega
      rw [h2, hsin p.1 (by omega), Nat.cast_sub (by omega), Real.sin_pi_sub]
  · have e1 : ∀ k ∈ Icc 1 (M + 1 - 1),
        1 / ((k : ℝ) * (((M + 1 : ℕ) : ℝ) - k)) * sin (k * π / ((M + 1 : ℕ) : ℝ)) *
          sin (π - k * π / ((M + 1 : ℕ) : ℝ)) =
        1 / ((M + 1 : ℕ) : ℝ) * (1 / (k : ℝ) * sin (k * π / ((M + 1 : ℕ) : ℝ)) ^ 2) +
        1 / ((M + 1 : ℕ) : ℝ) * (1 / (((M + 1 - k : ℕ) : ℝ)) *
          sin (((M + 1 - k : ℕ) : ℝ) * π / ((M + 1 : ℕ) : ℝ)) ^ 2) := by
      intro k hk
      have hk' := hk
      simp only [mem_Icc] at hk'
      rw [hsin k (by omega), Real.sin_pi_sub, hsub k hk]
      have hk0 : (k : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk'.1
        linarith
      have hk1 : ((M + 1 : ℕ) : ℝ) - k ≠ 0 := by
        have : (k : ℝ) + 1 ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ M + 1)
        linarith
      field_simp
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib]
    have hrefl : ∑ k ∈ Icc 1 (M + 1 - 1), 1 / ((M + 1 : ℕ) : ℝ) * (1 / (((M + 1 - k : ℕ) : ℝ)) *
          sin (((M + 1 - k : ℕ) : ℝ) * π / ((M + 1 : ℕ) : ℝ)) ^ 2) =
        ∑ k ∈ Icc 1 (M + 1 - 1), 1 / ((M + 1 : ℕ) : ℝ) * (1 / (k : ℝ) *
          sin (k * π / ((M + 1 : ℕ) : ℝ)) ^ 2) := by
      refine Finset.sum_nbij' (fun k => M + 1 - k) (fun k => M + 1 - k) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_coe, coe_Icc, Set.mem_Icc, mem_Icc] at hk ⊢
        omega
      · intro k hk
        simp only [Finset.mem_coe, coe_Icc, Set.mem_Icc, mem_Icc] at hk ⊢
        omega
      · intro k hk
        simp only [Finset.mem_coe, coe_Icc, Set.mem_Icc, mem_Icc] at hk ⊢
        omega
      · intro k hk
        simp only [Finset.mem_coe, coe_Icc, Set.mem_Icc, mem_Icc] at hk ⊢
        omega
      · intro k hk
        rfl
    rw [hrefl]
    have htop : Icc 1 (M + 1) = insert (M + 1) (Icc 1 (M + 1 - 1)) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [htop, Finset.sum_insert (by simp)]
    have hpi : sin (((M + 1 : ℕ) : ℝ) * π / ((M + 1 : ℕ) : ℝ)) = 0 := by
      have : ((M + 1 : ℕ) : ℝ) * π / ((M + 1 : ℕ) : ℝ) = π := by field_simp
      rw [this, Real.sin_pi]
    rw [hpi]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
