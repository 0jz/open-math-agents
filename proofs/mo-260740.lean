import OMAStatements.S_mo_260740
import Mathlib

namespace OMA.W277

theorem inner (n i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    ((Finset.Icc 2 (n + 1)).filter (fun a => (i + a) % n ≠ 0)).card = n - 1 := by
  have hn : 2 ≤ n := by omega
  set a0 : ℕ := if i = n - 1 then n + 1 else n - i with ha0
  have hmem : a0 ∈ Finset.Icc 2 (n + 1) := by
    rw [Finset.mem_Icc, ha0]; split_ifs <;> omega
  have heq : (Finset.Icc 2 (n + 1)).filter (fun a => (i + a) % n ≠ 0)
      = (Finset.Icc 2 (n + 1)).erase a0 := by
    ext a
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]
    constructor
    · rintro ⟨ha, hne⟩
      refine ⟨?_, ha⟩
      intro h
      apply hne
      rw [h, ha0]
      split_ifs with hc
      · have : i + (n + 1) = n * 2 := by omega
        rw [this]; exact Nat.mul_mod_right n 2
      · have : i + (n - i) = n := by omega
        rw [this]; exact Nat.mod_self n
    · rintro ⟨hne, ha⟩
      refine ⟨ha, ?_⟩
      intro h
      apply hne
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
      have hk3 : k < 3 := by
        by_contra hc
        have : 3 ≤ k := by omega
        have : n * 3 ≤ n * k := Nat.mul_le_mul_left n this
        omega
      rw [ha0]
      interval_cases k
      · omega
      · split_ifs <;> omega
      · split_ifs <;> omega
  rw [heq, Finset.card_erase_of_mem hmem, Nat.card_Icc]
  omega

theorem aux : ∀ n : ℕ, 0 < n → OMA.S_mo_260740.countAtLeastTwo n = (n - 1)^2 := by
  intro n hn
  classical
  have h1 : OMA.S_mo_260740.countAtLeastTwo n =
      ((Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 2 (n + 1)).filter
        fun p : ℕ × ℕ => (p.1 + p.2) % n ≠ 0).card := by
    unfold OMA.S_mo_260740.countAtLeastTwo
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, h⟩
      refine ⟨hp, ?_⟩
      have := h 1 (by norm_num)
      simpa [OMA.S_mo_260740.syzygy] using this
    · rintro ⟨hp, h⟩
      refine ⟨hp, ?_⟩
      intro k hk
      interval_cases k
      · simp only [Function.iterate_zero, id_eq]; omega
      · simpa [OMA.S_mo_260740.syzygy] using h
  rw [h1, Finset.card_filter, Finset.sum_product]
  have h2 : ∀ i ∈ Finset.Icc 1 (n - 1),
      (∑ a ∈ Finset.Icc 2 (n + 1), if (i + a) % n ≠ 0 then 1 else 0) = n - 1 := by
    intro i hi
    rw [← Finset.card_filter]
    rw [Finset.mem_Icc] at hi
    exact inner n i hi.1 hi.2
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  have : n - 1 + 1 - 1 = n - 1 := by omega
  rw [this, sq]

end OMA.W277

theorem OMA.solution : type_of% @OMA.S_mo_260740.main := OMA.W277.aux
