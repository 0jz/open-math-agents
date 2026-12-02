import OMAStatements.S_oeis_a202057

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a202057.main) := by
  intro h
  have hnsq : ¬ ∃ t : ℕ, t ^ 2 = 3 := by
    rintro ⟨t, ht⟩
    have : t ≤ 2 := by nlinarith
    interval_cases t <;> omega
  have hmord : OMA.S_oeis_a202057.mordellExtension 3 := by
    refine ⟨-2, by norm_num, ⟨1, 0⟩, ⟨0, 1⟩, ?_, Or.inr (by norm_num)⟩
    ext
    · simp [pow_succ, QuadraticAlgebra.re_ofNat]
      norm_num
    · simp [pow_succ, QuadraticAlgebra.im_ofNat]
  have hlist := (h 3 (by norm_num) hnsq).mp hmord
  have h3 := hlist.2 3 (by norm_num) (dvd_refl 3)
  norm_num at h3
