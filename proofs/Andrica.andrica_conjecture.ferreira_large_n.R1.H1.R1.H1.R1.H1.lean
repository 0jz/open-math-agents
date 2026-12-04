import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1
import Mathlib

-- Step Andrica.andrica_conjecture.ferreira_large_n.R1.H1.R1.H1.R1.H1: shift the index, x = m + 1.

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨N, hN⟩
  rw [Filter.eventually_atTop]
  refine ⟨N + 1, fun x hx => ?_⟩
  obtain ⟨p, h1, h2, hp⟩ := hN (x - 1) (by omega)
  have e : x - 1 + 1 = x := by omega
  rw [e] at h1 h2
  refine ⟨p, Finset.mem_Ioo.2 ⟨?_, h2⟩, hp⟩
  rw [mul_comm]
  exact h1
