import OMAStatements.S_arxiv_2105_08580
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_08580.main := by
  have h1 : OMA.S_arxiv_2105_08580.H 3 ![[2], [1], [1, 1]] ![0, 1, 2] =
      {-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} := by decide +kernel
  have h2 : OMA.S_arxiv_2105_08580.H 2 ![[3, 1], [2, 1, 1]] ![0, 2] =
      {-2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5} := by decide +kernel
  refine ⟨h1, ?_, ?_, ?_, ?_, h2, ?_, ?_⟩
  · rw [h1]
    decide
  · rw [h1]
    decide
  · rw [h1]
    decide
  · intro e he
    rw [h1, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro h hh hdvd
    have hcases : h = -2 ∨ h = -1 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hh
      omega
    have hne : h ≠ 0 := by omega
    have hle := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd)
    have habs : |h| ≤ 3 := by
      rw [abs_le]
      omega
    omega
  · rw [h2]
    decide
  · rw [h2]
    decide
