import OMAStatements.S_mo_239685

theorem OMA.solution : type_of% @OMA.S_mo_239685.main := by
  intro R _ h β central cancel normalized x y z
  have scale_commutator (u v : R) :
      h * (u * v - v * u) = (h * u) * v - v * (h * u) := by
    rw [mul_sub, ← mul_assoc h u v, ← mul_assoc h v u, central v, mul_assoc v h u]
  -- The two factors of h clear the two levels of the normalized bracket.
  apply cancel
  apply cancel
  simp only [mul_add, normalized, scale_commutator]
  noncomm_ring
