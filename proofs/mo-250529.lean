import OMAStatements.S_mo_250529
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250529.main) := by
  intro h
  have h1 := h 4 2 2 (fun n => if n = 4 then 1 else 0) 0 le_rfl le_rfl (by norm_num)
  have hP : OMA.S_mo_250529.primesIn 2 2 = {2} := by
    ext p
    simp only [OMA.S_mo_250529.primesIn, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    have : ⌊(2:ℝ)⌋₊ = 2 := by norm_num
    rw [this]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have : 2 ≤ p := by exact_mod_cast h3
      omega
    · rintro rfl
      refine ⟨by norm_num, Nat.prime_two, by norm_num⟩
  have hf8 : ⌊(2 * 4 : ℝ)⌋₊ = 8 := by
    have : (2 * 4 : ℝ) = (8 : ℕ) := by norm_num
    rw [this, Nat.floor_natCast]
  have hf4 : ⌊(2 * 4 / ((2:ℕ):ℝ) : ℝ)⌋₊ = 4 := by
    have : (2 * 4 / ((2:ℕ):ℝ) : ℝ) = (4 : ℕ) := by norm_num
    rw [this, Nat.floor_natCast]
  rw [hP] at h1
  have hL : ∑ n ∈ OMA.S_mo_250529.natsIn 4 (2 * 4), (fun n => if n = 4 then (1:ℂ) else 0) n / (n : ℂ) ^ (0:ℂ) = 1 := by
    rw [Finset.sum_eq_single 4]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h4
      exfalso
      apply h4
      simp only [OMA.S_mo_250529.natsIn, Finset.mem_filter, Finset.mem_range, hf8]
      norm_num
  have hR1 : ∑ m ∈ OMA.S_mo_250529.natsIn (4 / ((2:ℕ):ℝ)) (2 * 4 / ((2:ℕ):ℝ)),
          (fun n => if n = 4 then (1:ℂ) else 0) (2 * m) / ((2 * m : ℕ) : ℂ) ^ (0:ℂ) *
            (1 / (((({2} : Finset ℕ).filter (fun q => q ∣ m)).card : ℂ) + 1)) = 1 / 2 := by
    rw [Finset.sum_eq_single 2]
    · have : (({2} : Finset ℕ).filter (fun q => q ∣ 2)) = {2} := by decide
      rw [this]
      norm_num
    · intro b _ hb
      have : 2 * b ≠ 4 := by omega
      simp [this]
    · intro h4
      exfalso
      apply h4
      simp only [OMA.S_mo_250529.natsIn, Finset.mem_filter, Finset.mem_range, hf4]
      norm_num
  have hR2 : ∑ n ∈ (OMA.S_mo_250529.natsIn 4 (2 * 4)).filter (fun n => Nat.Coprime n (∏ p ∈ ({2} : Finset ℕ), p)),
          (fun n => if n = 4 then (1:ℂ) else 0) n / (n : ℂ) ^ (0:ℂ) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_filter] at hn
    have : n ≠ 4 := by
      rintro rfl
      have := hn.2
      revert this
      decide
    simp [this]
  rw [Finset.sum_singleton] at h1
  rw [hL, hR1, hR2] at h1
  norm_num at h1
