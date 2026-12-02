import OMAStatements.S_mo_280031

theorem OMA.solution : type_of% @OMA.S_mo_280031.main := by
  intro n hn a
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    dsimp [i₀, i₁] at this
    omega
  by_cases ha0 : a i₀ = 0
  · refine ⟨Pi.single i₀ 1, ⟨i₀, by simp⟩, ?_, fun i => ?_⟩
    · rw [Finset.sum_eq_single i₀]
      · simp [ha0]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hnn : 0 ≤ ∑ j : Fin n, |a j| := Finset.sum_nonneg fun j _ => abs_nonneg _
      by_cases hi : i = i₀
      · subst hi; simp; linarith
      · simp [Pi.single_eq_of_ne hi]; linarith
  · let x : Fin n → ℤ := fun j => if j = i₀ then a i₁ else if j = i₁ then -a i₀ else 0
    refine ⟨x, ⟨i₁, by simp [x, h01.symm, ha0]⟩, ?_, fun i => ?_⟩
    · have hsub : ∑ j : Fin n, a j * x j = ∑ j ∈ ({i₀, i₁} : Finset (Fin n)), a j * x j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [x, hj.1, hj.2]
      rw [hsub, Finset.sum_pair h01]
      simp [x, h01.symm]
      ring
    · have hnn : 0 ≤ ∑ j : Fin n, |a j| := Finset.sum_nonneg fun j _ => abs_nonneg _
      have hle : ∀ k : Fin n, |a k| ≤ ∑ j : Fin n, |a j| := fun k =>
        Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ k)
      dsimp only [x]
      split_ifs
      · linarith [hle i₁]
      · rw [abs_neg]; linarith [hle i₀]
      · rw [abs_zero]; linarith
