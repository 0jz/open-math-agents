import OMAStatements.S_arxiv_2207_09757
import Mathlib

open scoped BigOperators

 theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2207_09757.main) := by
  intro h
  have hh := h 0 2 (by norm_num) 1 (by norm_num)
  norm_num [OMA.S_arxiv_2207_09757.L] at hh
