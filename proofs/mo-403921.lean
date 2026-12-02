import OMAStatements.S_mo_403921
import Mathlib

theorem OMA.aux_z2_403921 : ∀ x : ZMod 2, x ≠ 0 → x ^ 4 - 1 = 0 := by decide

theorem OMA.aux_z3_403921 : ∀ x : ZMod 3, x ≠ 0 → x ^ 4 - 1 = 0 := by decide

theorem OMA.aux_z5_403921 : ∀ x : ZMod 5, x ≠ 0 → x ^ 4 - 1 = 0 := by decide

theorem OMA.aux_unit_403921 (p : ℕ) [Fact p.Prime] (z : ℤ) :
    IsUnit (z : ℤ_[p]) ↔ ¬ (p : ℤ) ∣ z := by
  rw [PadicInt.isUnit_iff, ← PadicInt.norm_int_lt_one_iff_dvd]
  have := PadicInt.norm_le_one (z : ℤ_[p])
  constructor
  · intro h; rw [h]; exact lt_irrefl _
  · intro h; exact le_antisymm this (not_lt.mp h)

theorem OMA.solution : type_of% @OMA.S_mo_403921.main := by
  intro p hp
  have hcast : ∀ u : ℤ, ((u : ℤ_[p]) ^ 4 - 1) = ((u ^ 4 - 1 : ℤ) : ℤ_[p]) := by
    intro u; push_cast; ring
  constructor
  · rintro ⟨u, h1, h2⟩
    rw [hcast, OMA.aux_unit_403921] at h2
    rw [OMA.aux_unit_403921] at h1
    by_contra hlt
    have hpr := hp.out
    have hp7 : p < 7 := by omega
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
    push_cast at h2
    interval_cases p
    · exact absurd hpr (by decide)
    · exact absurd hpr (by decide)
    · exact h2 (OMA.aux_z2_403921 _ h1)
    · exact h2 (OMA.aux_z3_403921 _ h1)
    · exact absurd hpr (by decide)
    · exact h2 (OMA.aux_z5_403921 _ h1)
    · exact absurd hpr (by decide)
  · intro h7
    refine ⟨2, ?_, ?_⟩
    · rw [OMA.aux_unit_403921]
      intro hd
      have := Int.le_of_dvd (by norm_num) hd
      omega
    · rw [hcast, OMA.aux_unit_403921]
      intro hd
      have hle := Int.le_of_dvd (by norm_num) hd
      have hpr := hp.out
      have hp15 : p ≤ 15 := by omega
      have hd' : p ∣ 15 := by
        have : (p : ℤ) ∣ ((15 : ℕ) : ℤ) := by simpa using hd
        exact Int.natCast_dvd_natCast.mp this
      have hd2 : p ∣ 3 * 5 := hd'
      rcases (Nat.Prime.dvd_mul hpr).mp hd2 with h3 | h5
      · have := Nat.le_of_dvd (by norm_num) h3
        omega
      · have := Nat.le_of_dvd (by norm_num) h5
        omega
