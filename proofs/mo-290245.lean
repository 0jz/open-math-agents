import OMAStatements.S_mo_290245
import Mathlib

open OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290245.main) := by
  intro h
  have hs := h 1 1 (-1) 0 0 0 1 1
  have hb : (1 : ℝ) ≠ 0 := by norm_num
  have hc : (1 : ℝ) * (1 - 0) * 1 + 1 * 0 - 1 * 0 + 0 * 0 + (-1) * (1 - 0) = 0 := by norm_num
  have hx := hs hb hc 0
  have hden : (0 : ℝ) * 0 * OMA.S_mo_290245.line 1 1 0 1 0 +
      0 * OMA.S_mo_290245.line 1 1 0 1 0 + 0 * 0 + 1 ≠ 0 := by norm_num
  have heq := hx hden
  have hd : deriv (OMA.S_mo_290245.line 1 1 0 1) 0 = -1 := by
    have hh : HasDerivAt (OMA.S_mo_290245.line 1 1 0 1) (-1) 0 := by
      change HasDerivAt (fun x : ℝ => -1 * x / (1 - 0) + 1) (-1) 0
      simpa [id_def] using ((hasDerivAt_id (0 : ℝ)).neg.add_const (1 : ℝ))
    exact hh.deriv
  rw [hd] at heq
  norm_num [OMA.S_mo_290245.line] at heq
