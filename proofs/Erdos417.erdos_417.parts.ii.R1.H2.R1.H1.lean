import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1_H2_R1

open Nat Set Filter
open scoped Topology Classical

theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_ii_R1_H2_R1.H1 := by
  intro h D W V
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN1, hN⟩ := h (m + 1) (by omega)
  refine ⟨N, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg _) hx
  set n := ⌊x⌋₊ with hn
  have hNn : N ≤ n := Nat.le_floor hx
  have hle : ∀ k : ℕ, (k : ℝ) ≤ x ↔ k ≤ n := fun k => (Nat.le_floor_iff hx0).symm
  have hD : D x = ↑((Finset.Icc 1 n).image totient) := by
    ext k
    simp only [D, Set.mem_image, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; exact ⟨j, ⟨h1, (hle j).mp h2⟩, rfl⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; exact ⟨j, ⟨h1, (hle j).mpr h2⟩, rfl⟩
  set T := ((Finset.range (n + 1)).filter (fun k => k ∈ range totient)) \
      ((Finset.Icc 1 (2 * n)).image totient) with hT
  have hsub : V x \ W x ⊆ ↑T := by
    rintro k ⟨⟨hk1, hk2⟩, hk3⟩
    simp only [hT, Finset.coe_sdiff, Finset.coe_filter, Finset.coe_image, Finset.coe_Icc,
      Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_range, Set.mem_image, Set.mem_Icc]
    refine ⟨⟨by have := (hle k).mp hk2; omega, hk1⟩, ?_⟩
    rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
    apply hk3
    refine ⟨hk2, j, ⟨hj1, ?_⟩, rfl⟩
    have : (j : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hj2
    have : (n : ℝ) ≤ x := Nat.floor_le hx0
    linarith
  have hcard : ((V x \ W x).ncard : ℝ) ≤ T.card := by
    have := Set.ncard_le_ncard hsub (Finset.finite_toSet T)
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  have hmain := hN n hNn
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hT' : ((m : ℝ) + 1) * T.card ≤ ((Finset.Icc 1 n).image totient).card := by
    exact_mod_cast hmain
  rw [hD, Set.ncard_coe_finset]
  have hnn : (0 : ℝ) ≤ ((V x \ W x).ncard : ℝ) / (((Finset.Icc 1 n).image totient).card : ℝ) := by
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  rcases Nat.eq_zero_or_pos ((Finset.Icc 1 n).image totient).card with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]; exact hε
  have hposR : (0 : ℝ) < (((Finset.Icc 1 n).image totient).card : ℝ) := by exact_mod_cast hpos
  rw [div_lt_iff₀ hposR]
  have h1 : (T.card : ℝ) ≤ (1 / ((m : ℝ) + 1)) * ((Finset.Icc 1 n).image totient).card := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm1]; linarith
  calc ((V x \ W x).ncard : ℝ) ≤ T.card := hcard
    _ ≤ (1 / ((m : ℝ) + 1)) * ((Finset.Icc 1 n).image totient).card := h1
    _ < ε * ((Finset.Icc 1 n).image totient).card := by gcongr
