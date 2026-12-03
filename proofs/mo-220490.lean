import OMAStatements.S_mo_220490

theorem OMA.solution : type_of% @OMA.S_mo_220490.main := by
  intro n P Q hP hQ
  have h : (P + Q) * (P + Q) = (P + Q) + (P * Q + Q * P) := by
    have e : (P + Q) * (P + Q) = P * P + (P * Q + Q * P) + Q * Q := by noncomm_ring
    rw [e, hP, hQ]; abel
  rw [h]
  simp
