import OMAStatements.S_arxiv_2111_07630

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_07630.main := by
  intro u a b hu1 hub
  simp only [dotProduct, crossProduct, LinearMap.mk₂_apply, Fin.sum_univ_three, Pi.sub_apply,
    Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hu1 hub ⊢
  constructor
  · linear_combination -(b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) * hu1 +
      (u 0 * b 0 + u 1 * b 1 + u 2 * b 2) * hub
  · linear_combination -(b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) * hu1 +
      (u 0 * b 0 + u 1 * b 1 + u 2 * b 2) * hub
