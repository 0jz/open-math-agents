import OMAStatements.S_mo_149397

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_149397.main := by
  intro n hn X t h
  by_contra hnone
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (∑ i : Fin n, X i) < ∑ _i : Fin n, t :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun i _ => lt_of_not_ge (fun hi => hnone ⟨i, hi⟩))
  have hlt : (∑ i : Fin n, X i) < t * (n : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hs
  exact (not_lt_of_ge ((le_div_iff₀ hnR).mp h)) hlt
