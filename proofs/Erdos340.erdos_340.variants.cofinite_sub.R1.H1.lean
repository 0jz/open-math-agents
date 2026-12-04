import OMAReductions.R_Erdos340_erdos_340_variants_cofinite_sub_R1
import Mathlib

-- Step Erdos340.erdos_340.variants.cofinite_sub.R1.H1: every n beyond the threshold is a difference, so the exceptions lie below it.

open scoped Pointwise in
theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants_cofinite_sub_R1.H1 := by
  rintro ⟨N, hN⟩
  rw [Filter.eventually_cofinite]
  apply (Set.finite_Iio N).subset
  intro n hn
  simp only [Set.mem_Iio]
  by_contra hc
  obtain ⟨i, d, -, he⟩ := hN n (not_lt.mp hc)
  exact hn ⟨_, ⟨i + d, rfl⟩, _, ⟨i, rfl⟩, by show Finset.greedySidon (i + d) - Finset.greedySidon i = n; rw [he]; omega⟩
