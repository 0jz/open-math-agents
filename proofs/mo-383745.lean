import OMAStatements.S_mo_383745

open OMA.S_mo_383745 Matrix Real

-- The kernel direction of the correlation matrix is the all-ones vector.
-- Testing the transformed form there would force arcsin (1/2) ≥ π/4.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383745.main) := by
  intro h
  obtain ⟨a, _, _, ha⟩ := h 3 (of fun i j => if i = j then 1 else -(1 / 2))
    ⟨.ext fun i j => by simp [eq_comm], fun v => by
      simp [quadratic, Fin.sum_univ_three]
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0 + v 1 - 2 * v 2)]⟩ (by simp)
  have hn := ha fun _ => 1
  norm_num [quadratic, entryArcsine, Fin.sum_univ_three, smul_apply, arcsin_neg] at hn
  have := (@pi_div_four_le_arcsin (1 / 2)).mp (by linarith)
  linarith [one_lt_sqrt_two]
