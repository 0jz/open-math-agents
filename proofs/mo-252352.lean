import OMAStatements.S_mo_252352
import Mathlib

open OMA.S_mo_252352 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by
  intro hmain
  let p : ℝ[X] := X ^ 2
  have hdeg : p.natDegree = 2 * 1 := by
    simp [p]
  have heven : p.comp (-X) = p := by
    simp [p, pow_two]
  have hroots : p.roots.card = p.natDegree := by
    simp [p]
  obtain ⟨q, hqdeg, _, hpq⟩ := hmain 1 p (by omega) hdeg heven hroots
  have hqcomp_deg : (q.comp (-X)).natDegree = 1 := by
    rw [Polynomial.natDegree_comp, hqdeg]
    simp
  have hqcomp_lc : (q.comp (-X)).leadingCoeff = -q.leadingCoeff := by
    have h1 : (q.comp (-X)).leadingCoeff = q.leadingCoeff * (-X : ℝ[X]).leadingCoeff ^ q.natDegree :=
      Polynomial.leadingCoeff_comp (by simp)
    rw [h1, hqdeg, pow_one, Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X]
    ring
  have hlc_mul : (q * q.comp (-X)).leadingCoeff = -(q.leadingCoeff ^ 2) := by
    rw [Polynomial.leadingCoeff_mul, hqcomp_lc]
    ring
  have hlc_p : p.leadingCoeff = 1 := by
    simp [p]
  have hcontr : (1 : ℝ) = -(q.leadingCoeff ^ 2) := by
    rw [← hlc_p, hpq, hlc_mul]
  have hsq : 0 ≤ q.leadingCoeff ^ 2 := sq_nonneg _
  linarith
