import OMAStatements.S_mo_214771
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_214771.main := by
  intro n pairs lcms products
  have hmem : ∀ p : ℕ × ℕ, p ∈ pairs ↔ (1 ≤ p.1 ∧ p.1 ≤ n) ∧ (1 ≤ p.2 ∧ p.2 ≤ n) := by
    intro p
    show p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n ↔ _
    simp only [Finset.mem_product, Finset.mem_Icc]
  have hsub : lcms ⊆ products := by
    intro x hx
    simp only [lcms, products, Finset.mem_image, hmem] at hx ⊢
    obtain ⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl⟩ := hx
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ (by omega)
    refine ⟨⟨a, b / Nat.gcd a b⟩, ⟨⟨ha1, ha2⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · exact Nat.div_pos (Nat.gcd_le_right _ (by omega)) hg
    · exact le_trans (Nat.div_le_self _ _) hb2
    · simp only
      rw [Nat.lcm, Nat.mul_div_assoc _ (Nat.gcd_dvd_right a b)]
  refine ⟨Finset.card_le_card hsub, fun hn => Finset.card_lt_card ?_⟩
  refine (Finset.ssubset_iff_of_subset hsub).2 ⟨n * n, ?_, ?_⟩
  · simp only [products, Finset.mem_image, hmem]
    exact ⟨⟨n, n⟩, ⟨⟨by omega, le_rfl⟩, ⟨by omega, le_rfl⟩⟩, rfl⟩
  · simp only [lcms, Finset.mem_image, hmem, not_exists, not_and]
    rintro ⟨a, b⟩ ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ h
    simp only at h
    have hle : Nat.lcm a b ≤ a * b := by
      have := Nat.gcd_mul_lcm a b
      have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ (by omega)
      nlinarith
    have hlea : Nat.lcm a b ≤ n * b := le_trans hle (Nat.mul_le_mul_right _ ha2)
    have hab : a = n := by
      by_contra hne
      have : a * b < n * b := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have : n * b ≤ n * n := Nat.mul_le_mul_left _ hb2
      omega
    have hbb : b = n := by
      by_contra hne
      have : n * b < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    rw [hab, hbb] at h
    rw [Nat.lcm_self] at h
    have : n * 1 < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
