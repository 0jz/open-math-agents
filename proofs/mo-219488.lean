import OMAStatements.S_mo_219488

theorem OMA.solution : type_of% @OMA.S_mo_219488.main := by
  intro a b d
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  change ((a * 1 + b * 1 - (1 * a + 1 * b)) ^ 2 +
    (a * 1 + b * 1 - (1 * b + 1 * d)) ^ 2) +
    ((b * 1 + d * 1 - (1 * a + 1 * b)) ^ 2 +
    (b * 1 + d * 1 - (1 * b + 1 * d)) ^ 2) = 2 * (a - d) ^ 2
  ring