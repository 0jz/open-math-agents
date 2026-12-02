import OMAStatements.S_mo_411905

open OMA.S_mo_411905

theorem OMA.solution : type_of% @OMA.S_mo_411905.main := by
  refine ⟨?_, ?_⟩
  · rintro n A - ⟨w, hwpos, hdom⟩ μ hμ
    obtain ⟨v, hv, hvnz⟩ := hμ.exists_hasEigenvector
    have heq : ∀ i, μ * v i = ∑ j, (A i j : ℂ) * v j := by
      intro i
      have := congrFun (Module.End.mem_eigenspace_iff.mp hv) i
      rw [Matrix.toLin'_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [← this]
      simp [Matrix.mulVec, dotProduct]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hvnz
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖ / w j)
      ⟨k, Finset.mem_univ k⟩
    have htpos : 0 < ‖v i‖ / w i :=
      lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hk) (hwpos k)) (hi k (Finset.mem_univ k))
    have hvi : ‖v i‖ = w i * (‖v i‖ / w i) := by field_simp [(hwpos i).ne']
    have hvj : ∀ j, ‖v j‖ ≤ w j * (‖v i‖ / w i) := by
      intro j
      have := hi j (Finset.mem_univ j)
      rw [div_le_iff₀ (hwpos j)] at this
      calc ‖v j‖ ≤ ‖v i‖ / w i * w j := this
        _ = w j * (‖v i‖ / w i) := mul_comm _ _
    have hsplit : (μ - A i i) * v i = ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j := by
      rw [sub_mul, heq i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
    have hnorm : ‖μ - A i i‖ * ‖v i‖ < A i i * ‖v i‖ := by
      calc ‖μ - A i i‖ * ‖v i‖ = ‖∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j‖ := by
            rw [← norm_mul, hsplit]
        _ ≤ ∑ j ∈ Finset.univ.erase i, ‖(A i j : ℂ) * v j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * w j * (‖v i‖ / w i) := by
            apply Finset.sum_le_sum; intro j _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hvj j) (abs_nonneg _)
        _ = (∑ j ∈ Finset.univ.erase i, |A i j| * w j) * (‖v i‖ / w i) := by
            rw [Finset.sum_mul]
        _ < (A i i * w i) * (‖v i‖ / w i) := mul_lt_mul_of_pos_right (hdom i) htpos
        _ = A i i * ‖v i‖ := by rw [mul_assoc, ← hvi]
    have hlt : ‖μ - A i i‖ < A i i := lt_of_mul_lt_mul_right hnorm (norm_nonneg _)
    have hre := Complex.abs_re_le_norm (μ - A i i)
    rw [Complex.sub_re, Complex.ofReal_re] at hre
    linarith [neg_abs_le (μ.re - A i i)]
  · refine ⟨!![1, 2; 2, 7], ?_, ?_, ⟨0, ?_⟩, ⟨![3, 1], ?_⟩⟩
    · unfold Matrix.IsSymm
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i; fin_cases i <;> norm_num
    · rw [rowRadius, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_two]
      norm_num
    · unfold weightedDominance
      refine ⟨?_, ?_⟩
      · intro i; fin_cases i <;> norm_num
      · intro i
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_two]
        fin_cases i <;> norm_num
