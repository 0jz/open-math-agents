import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H1_R1
import Mathlib

-- Step JugglerConjecture.juggler_conjecture.R2.H1.R1.H1: an orbit returning below B infinitely often does not tend to infinity.

theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R1.H1 := by
  intro h n hn ht
  obtain ⟨B, hB⟩ := h n hn
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (ht.eventually (Filter.eventually_ge_atTop (B + 1)))
  obtain ⟨k, hk, hkB⟩ := hB K
  have := hK k hk
  omega
