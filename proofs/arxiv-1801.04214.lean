import OMAStatements.S_arxiv_1801_04214
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_04214.main) := by
  intro h
  have hh := h 2 2 5 2 1 (by norm_num) (by norm_num) (by norm_num)
  have hu : IsUnit (⟨9, 4⟩ : ℤ√(5 : ℤ)) :=
    ⟨⟨⟨9, 4⟩, ⟨9, -4⟩, by decide, by decide⟩, rfl⟩
  obtain ⟨a, b, ha, hb⟩ := hh.mp hu
  norm_num at ha
  omega
