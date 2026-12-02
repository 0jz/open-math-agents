import OMAStatements.S_mo_482125
import Mathlib

open OMA.S_mo_482125

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482125.main) := by
  intro hmain
  refine hmain 1 (by norm_num) ⟨fun θ => 1 / (1 + θ), ?_, by norm_num, ?_⟩
  · intro θ hθ
    have hpos : 1 + θ ≠ 0 := by linarith
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 θ := by
      simpa using (hasDerivAt_id θ).const_add 1
    have hd : HasDerivAt (fun t : ℝ => 1 / (1 + t)) ((0 * (1 + θ) - 1 * 1) / (1 + θ) ^ 2) θ :=
      (hasDerivAt_const θ (1 : ℝ)).div h1 hpos
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    field_simp [hpos]
    ring
  · have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have hd0 : HasDerivAt (fun t : ℝ => 1 / (1 + t)) ((0 * (1 + 0) - 1 * 1) / (1 + 0) ^ 2) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div h1 (by norm_num)
    rw [hd0.deriv]
    norm_num
