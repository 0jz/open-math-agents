import OMAStatements.S_arxiv_2307_02515

open OMA.S_arxiv_2307_02515

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_02515.main := by
  intro X _ I _ w x y z w₀ x₀ y₀ z₀ C hC hbound hx hy hz ε hε
  have hδ : 0 < ε / (3 * C) := by positivity
  have hmem :
      ({n | ε / (3 * C) < ‖x n - x₀‖} ∪ {n | ε / (3 * C) < ‖y n - y₀‖}) ∪
        {n | ε / (3 * C) < ‖z n - z₀‖} ∈ I :=
    I.sup_mem (I.sup_mem (hx _ hδ) (hy _ hδ)) (hz _ hδ)
  refine I.lower ?_ hmem
  intro n hn
  by_contra hnot
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hnot
  rcases hnot with ⟨⟨hxn, hyn⟩, hzn⟩
  have hle : ‖w n - w₀‖ ≤ ε := by
    calc
      ‖w n - w₀‖ ≤ C * (‖x n - x₀‖ + ‖y n - y₀‖ + ‖z n - z₀‖) := hbound n
      _ ≤ C * (ε / (3 * C) + ε / (3 * C) + ε / (3 * C)) := by
        gcongr
      _ = ε := by field_simp [hC.ne']; ring
  linarith [show ε < ‖w n - w₀‖ from hn]
