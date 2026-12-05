import OMAStatements.S_mo_360524
import Mathlib

open OMA.S_mo_360524

theorem OMA.opt_eq (x y : ℝ) (a b : ℚ) : opt x y a b = x * y - (x - a) * (y - b) := by
  unfold opt
  rw [Rat.smul_def, Rat.smul_def]
  push_cast
  ring

theorem OMA.lower_lt {x y t : ℝ} (h : lower x y t) : t < x * y := by
  obtain ⟨a, b, hab, rfl⟩ := h
  rw [OMA.opt_eq]
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]
  · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]

theorem OMA.upper_gt {x y t : ℝ} (h : upper x y t) : x * y < t := by
  obtain ⟨a, b, hab, rfl⟩ := h
  rw [OMA.opt_eq]
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]
  · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]

theorem OMA.lower_dense (x y ε : ℝ) (hε : 0 < ε) : ∃ t, lower x y t ∧ x * y - ε < t := by
  have hδ : 0 < min 1 ε := lt_min one_pos hε
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - min 1 ε < x by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show y - min 1 ε < y by linarith)
  refine ⟨opt x y a b, ⟨a, b, Or.inl ⟨ha2, hb2⟩, rfl⟩, ?_⟩
  rw [OMA.opt_eq]
  have h3 : (x - a) * (y - b) < min 1 ε * min 1 ε := by
    apply mul_lt_mul'' <;> linarith
  have h4 : min 1 ε * min 1 ε ≤ 1 * ε :=
    mul_le_mul (min_le_left _ _) (min_le_right _ _) hδ.le zero_le_one
  linarith

theorem OMA.upper_dense (x y ε : ℝ) (hε : 0 < ε) : ∃ t, upper x y t ∧ t < x * y + ε := by
  have hδ : 0 < min 1 ε := lt_min one_pos hε
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - min 1 ε < x by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show y < y + min 1 ε by linarith)
  refine ⟨opt x y a b, ⟨a, b, Or.inl ⟨ha2, hb1⟩, rfl⟩, ?_⟩
  rw [OMA.opt_eq]
  have h3 : (x - a) * (b - y) < min 1 ε * min 1 ε := by
    apply mul_lt_mul'' <;> linarith
  have h4 : min 1 ε * min 1 ε ≤ 1 * ε :=
    mul_le_mul (min_le_left _ _) (min_le_right _ _) hδ.le zero_le_one
  nlinarith

theorem OMA.conwayMul_eq (x y : ℝ) : conwayMul x y = x * y := by
  unfold conwayMul
  apply IsLUB.csSup_eq
  · constructor
    · intro t ht
      exact (OMA.lower_lt ht).le
    · intro u hu
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨t, ht, ht2⟩ := OMA.lower_dense x y (x * y - u) (by linarith)
      have := hu ht
      linarith
  · obtain ⟨t, ht, -⟩ := OMA.lower_dense x y 1 one_pos
    exact ⟨t, ht⟩

theorem OMA.represents_iff (x y z : ℝ) : Represents x y z ↔ z = x * y := by
  constructor
  · intro h
    apply le_antisymm
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      obtain ⟨t, ht, ht2⟩ := ((h q).1).1 hq2
      have := OMA.lower_lt ht
      linarith
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      obtain ⟨t, ht, ht2⟩ := OMA.lower_dense x y (x * y - q) (by linarith)
      have := ((h q).1).2 ⟨t, ht, by linarith⟩
      linarith
  · rintro rfl q
    constructor
    · constructor
      · intro hq
        obtain ⟨t, ht, ht2⟩ := OMA.lower_dense x y (x * y - q) (by linarith)
        exact ⟨t, ht, by linarith⟩
      · rintro ⟨t, ht, ht2⟩
        have := OMA.lower_lt ht
        linarith
    · constructor
      · intro hq
        obtain ⟨t, ht, ht2⟩ := OMA.upper_dense x y (q - x * y) (by linarith)
        exact ⟨t, ht, by linarith⟩
      · rintro ⟨t, ht, ht2⟩
        have := OMA.upper_gt ht
        linarith

theorem OMA.solution : type_of% @OMA.S_mo_360524.main := by
  refine ⟨fun x y => ?_, fun x y z => ?_, fun x y z => ?_⟩
  · rw [OMA.represents_iff, OMA.conwayMul_eq]
  · rw [OMA.represents_iff, OMA.conwayMul_eq]
  · simp only [OMA.conwayMul_eq, mul_assoc]
