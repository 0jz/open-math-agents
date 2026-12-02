import OMAStatements.S_mo_458204
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_458204.main := by
  intro n hn x hx
  set M := univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ x with hM
  have hle : ∀ i, x i ≤ M := fun i => le_sup' x (mem_univ i)
  obtain ⟨i0, -, hi0⟩ := exists_mem_eq_sup' ⟨⟨0, hn⟩, mem_univ _⟩ x
  rw [← hM] at hi0
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set S := ∑ i, x i with hS
  set Q := ∑ i, x i ^ 2 with hQ
  set y : Fin n → ℝ := fun i => M - x i with hy
  have hy0 : ∀ i, 0 ≤ y i := fun i => by simp only [hy]; linarith [hle i]
  have hyi0 : y i0 = 0 := by simp only [hy]; rw [hi0]; ring
  set T := ∑ i, y i with hT
  have hTeq : T = n * M - S := by
    simp only [hT, hy, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rfl
  have hYeq : ∑ i, y i ^ 2 = n * M ^ 2 - 2 * M * S + Q := by
    have : ∀ i, y i ^ 2 = M ^ 2 - 2 * M * x i + x i ^ 2 := fun i => by simp only [hy]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rfl
  have hkey : n * Q - S ^ 2 = n * ∑ i, y i ^ 2 - T ^ 2 := by rw [hYeq, hTeq]; ring
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun i _ => hy0 i)
  have hsumM : S ≤ n * M := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hnpos]; linarith
  · rw [hi0]
    exact Finset.single_le_sum (fun i _ => (hx i).le) (mem_univ i0)
  · rw [le_div_iff₀ hnpos]
    have hCS : T ^ 2 ≤ ((n : ℝ) - 1) * ∑ i, y i ^ 2 := by
      have h1 : ∑ i ∈ univ.erase i0, y i = T := Finset.sum_erase _ hyi0
      have h2 : ∑ i ∈ univ.erase i0, y i ^ 2 = ∑ i, y i ^ 2 :=
        Finset.sum_erase _ (by rw [hyi0]; ring)
      have h3 := sq_sum_le_card_mul_sum_sq (s := univ.erase i0) (f := y)
      rw [h1, h2, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin,
        Nat.cast_pred hn] at h3
      exact h3
    have hsq : n * M - S ≤ √(((n : ℝ) - 1) * (n * Q - S ^ 2)) := by
      apply Real.le_sqrt_of_sq_le
      rw [← hTeq, hkey]
      have : n * T ^ 2 ≤ n * (((n : ℝ) - 1) * ∑ i, y i ^ 2) :=
        mul_le_mul_of_nonneg_left hCS hnpos.le
      nlinarith
    linarith
  · rw [div_le_iff₀ hnpos]
    have hYT : ∑ i, y i ^ 2 ≤ T ^ 2 := by
      calc ∑ i, y i ^ 2 = ∑ i, y i * y i := by simp [sq]
        _ ≤ ∑ i, y i * T := Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hy0 j) (mem_univ i))
              (hy0 i))
        _ = T ^ 2 := by rw [← Finset.sum_mul]; ring
    have hsq : √((n * Q - S ^ 2) / ((n : ℝ) - 1)) ≤ n * M - S := by
      rw [← hTeq]
      apply Real.sqrt_le_iff.mpr
      refine ⟨hT0, ?_⟩
      rcases Nat.lt_or_ge 1 n with h | h
      · have : (1 : ℝ) < n := by exact_mod_cast h
        rw [div_le_iff₀ (by linarith), hkey]
        nlinarith
      · have : (n : ℝ) = 1 := by exact_mod_cast le_antisymm h hn
        rw [this]; simp; positivity
    linarith
