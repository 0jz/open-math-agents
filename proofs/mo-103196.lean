import OMAStatements.S_mo_103196

open Polynomial
open OMA.S_mo_103196 (f g weight)

lemma oma103196_products (N : ℕ) :
    f N * (X + 1) = (X ^ (N + 1) + X ^ N + X ^ 4 + 1) ∧
    g N * (X + 1) = (X ^ (N + 1) + X ^ N + X ^ 5 + 1) := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  have hz : (1 : (ZMod 2)[X]) + 1 = 0 := by
    simpa using congrArg C h
  constructor
  · unfold f
    rw [pow_succ]
    linear_combination (X ^ 3 + X ^ 2 + X) * hz
  · unfold g
    rw [pow_succ]
    linear_combination (X ^ 4 + X ^ 3 + X ^ 2 + X) * hz

lemma oma103196_weight_add (p q : (ZMod 2)[X]) : weight (p + q) ≤ weight p + weight q := by
  unfold weight
  exact (Finset.card_le_card support_add).trans (Finset.card_union_le _ _)

lemma oma103196_upper (N k : ℕ) :
    weight (X ^ (N + 1) + X ^ N + X ^ k + 1) ≤ 4 := by
  have hs : (1 : (ZMod 2)[X]).support = {0} := by
    simpa only [pow_zero] using (support_X_pow (R := ZMod 2) 0)
  have h₁ := oma103196_weight_add (X ^ (N + 1)) (X ^ N)
  have h₂ := oma103196_weight_add (X ^ (N + 1) + X ^ N) (X ^ k)
  have h₃ := oma103196_weight_add (X ^ (N + 1) + X ^ N + X ^ k) 1
  simp only [weight, support_X_pow, hs, Finset.card_singleton] at h₁ h₂ h₃ ⊢
  omega

lemma oma103196_supports (N : ℕ) (hN : 6 ≤ N) :
    (f N).support = {N, 3, 2, 1, 0} ∧ (g N).support = {N, 4, 3, 2, 1, 0} := by
  constructor <;> ext k <;>
    simp only [f, g, mem_support_iff, coeff_add, coeff_X_pow, coeff_X, coeff_one,
      Finset.mem_insert, Finset.mem_singleton]
  all_goals
    by_cases hsmall : k ≤ 4
    · have hk : N ≠ k := by omega
      interval_cases k <;> simp_all [eq_comm]
    · have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      have h2 : k ≠ 2 := by omega
      have h3 : k ≠ 3 := by omega
      have h4 : k ≠ 4 := by omega
      by_cases hk : k = N <;> simp_all [eq_comm]

lemma oma103196_lower (N : ℕ) (hN : 6 ≤ N) :
    9 ≤ weight (f N) + weight (g N) := by
  rcases oma103196_supports N hN with ⟨hf, hg⟩
  have h0 : N ≠ 0 := by omega
  have h1 : N ≠ 1 := by omega
  have h2 : N ≠ 2 := by omega
  have h3 : N ≠ 3 := by omega
  have h4 : N ≠ 4 := by omega
  simp [weight, hf, hg, Finset.card_insert_of_notMem, h0, h1, h2, h3, h4]

theorem OMA.solution : type_of% @OMA.S_mo_103196.main := by
  intro N hN
  constructor
  · intro h
    have hc := congrArg (fun q : (ZMod 2)[X] => q.coeff 0) h
    simp at hc
  · rcases oma103196_products N with ⟨hf, hg⟩
    rw [hf, hg]
    have h4 := oma103196_upper N 4
    have h5 := oma103196_upper N 5
    have hl := oma103196_lower N hN
    omega