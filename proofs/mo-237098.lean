import OMAStatements.S_mo_237098
import Mathlib

lemma ratio_formula (n : ℕ) :
    OMA.S_mo_237098.ratio n = ((n : ℚ) + 3) / 2 - 1 / (2 * ((n : ℚ) + 3)) := by
  unfold OMA.S_mo_237098.ratio
  field_simp

lemma ratio_strictMono : StrictMono OMA.S_mo_237098.ratio := by
  intro m n hmn
  rw [ratio_formula, ratio_formula]
  have hcast : (m : ℚ) < n := by exact_mod_cast hmn
  have hm : 0 < (m : ℚ) + 3 := by positivity
  have hn : 0 < (n : ℚ) + 3 := by positivity
  have hfrac :
      1 / (2 * ((n : ℚ) + 3)) < 1 / (2 * ((m : ℚ) + 3)) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_237098.main := by
  constructor
  · intro t
    ring
  constructor
  · intro n
    unfold OMA.S_mo_237098.ratio
    have h : (0 : ℚ) < (n : ℚ) + 3 := by positivity
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith
  constructor
  · exact ratio_strictMono
  · exact Set.infinite_range_of_injective ratio_strictMono.injective
