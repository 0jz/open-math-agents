import OMAStatements.S_mo_231932
import Mathlib

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_231932.main := by
  intro p hp hp1
  constructor
  · intro x hx hx1
    by_cases h : x < p
    · simp [OMA.S_mo_231932.enc, OMA.S_mo_231932.dec, h]
      constructor
      · positivity
      constructor
      · apply (div_lt_iff₀ hp).2
        linarith
      · field_simp
    · simp [OMA.S_mo_231932.enc, OMA.S_mo_231932.dec, h]
      constructor
      · apply div_nonneg <;> linarith
      constructor
      · apply (div_lt_iff₀ (by linarith)).2
        linarith
      · field_simp
        grind
  · intro b u hu hu1
    cases b with
    | false =>
      have hnon : ¬ (p + (1-p)*u < p) := by nlinarith
      have hnon' : ¬ ((1-p)*u < 0) := by grind
      simp [OMA.S_mo_231932.dec, OMA.S_mo_231932.enc, hnon, hnon']
      constructor
      · nlinarith
      constructor
      · nlinarith
      · field_simp
        grind
    | true =>
      have hlt : p*u < p := by nlinarith
      have hpos : p*u < 1 := by nlinarith
      have hif : p*u < p := hlt
      simp [OMA.S_mo_231932.dec, OMA.S_mo_231932.enc, hif]
      constructor
      · positivity
      constructor
      · exact hpos
      · field_simp
