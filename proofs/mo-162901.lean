import OMAStatements.S_mo_162901
import Mathlib.Tactic.Linarith

open OMA.S_mo_162901

theorem OMA.solution : type_of% @OMA.S_mo_162901.main := by
  intro X d d₀ α β hd hd₀ hr
  obtain ⟨hα, _, hbound⟩ := hr
  obtain ⟨hdzero, hdsym, _⟩ := hd
  obtain ⟨hd₀zero, hd₀sym, hd₀tri⟩ := hd₀
  constructor
  · intro x y
    have h := hbound x y x
    have hx : d x x = 0 := (hdzero x x).2 rfl
    have hx₀ : d₀ x x = 0 := (hd₀zero x x).2 rfl
    simp only [defect, hx, hx₀, sub_zero, hdsym y x, hd₀sym y x] at h
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  · intro x y z
    obtain ⟨hlo, hhi⟩ := hbound x y z
    constructor
    · intro h
      rw [h] at hlo
      have hnonneg : 0 ≤ defect d₀ x y z := sub_nonneg.mpr (hd₀tri x y z)
      by_contra hn
      exact (not_lt_of_ge hlo) (mul_pos hα (lt_of_le_of_ne hnonneg (Ne.symm hn)))
    · intro h
      rw [h, mul_zero] at hlo hhi
      exact le_antisymm hhi hlo
