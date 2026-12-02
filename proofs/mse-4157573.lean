import OMAStatements.S_mse_4157573

theorem OMA.solution : type_of% @OMA.S_mse_4157573.main := by
  intro m p k hm hp
  have hm2 : m ^ 2 % 4 = 1 := by
    have h1 : m = 2 * (m / 2) + 1 := by omega
    rw [h1]
    ring_nf
    omega
  have hpk : p ^ k % 4 = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Int.mul_emod, ih, hp]
      norm_num
  have h0 : (m ^ 2 - p ^ k) % 4 = 0 := by
    rw [Int.sub_emod, hm2, hpk]
    norm_num
  refine ⟨h0, ?_⟩
  intro h6
  rw [h6] at h0
  norm_num at h0
