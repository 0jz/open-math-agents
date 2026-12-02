import OMAStatements.S_mo_495297

open Polynomial OMA.S_mo_495297

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495297.main) := by
  intro h
  have hpc : pc (X ^ 2 : ℚ[X]) = X ^ 2 := by simp [pc]
  have hcrit : ∀ w, w ∈ critVal (X ^ 2) → w = 0 := by
    rintro w ⟨z, hz, rfl⟩
    rw [hpc] at hz ⊢
    simp at hz
    simp [hz]
  have hb : (1 : ℂ) ∉ critVal (X ^ 2) := fun hm => one_ne_zero (hcrit 1 hm)
  obtain ⟨e⟩ := h (X ^ 2) (by simp) 1 hb
  have h1 : (pc (X ^ 2 : ℚ[X])).eval (1 : ℂ) = 1 := by simp [hpc]
  have hm1 : (pc (X ^ 2 : ℚ[X])).eval (-1 : ℂ) = 1 := by simp [hpc]
  let a : Fiber (X ^ 2) 1 := ⟨1, h1⟩
  let a' : Fiber (X ^ 2) 1 := ⟨-1, hm1⟩
  have hne : a ≠ a' := by
    intro h
    have := congrArg Subtype.val h
    simp only [a, a'] at this
    norm_num at this
  let γ : Path (1 : ℂ) 1 :=
    ⟨⟨fun t => Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)), by fun_prop⟩,
      by simp, by simp⟩
  let Γ0 : Path (1 : ℂ) (-1) :=
    ⟨⟨fun t => Complex.exp (Real.pi * Complex.I * ((t : ℝ) : ℂ)), by fun_prop⟩,
      by simp, by simp⟩
  let Γ1 : Path (-1 : ℂ) 1 :=
    ⟨⟨fun t => -Complex.exp (Real.pi * Complex.I * ((t : ℝ) : ℂ)), by fun_prop⟩,
      by simp, by simp⟩
  have hsq : ∀ t : unitInterval, Complex.exp (Real.pi * Complex.I * ((t : ℝ) : ℂ)) ^ 2 =
      Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) := by
    intro t
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hσ : IsMonodromy (X ^ 2) 1 (Equiv.swap a a') := by
    refine ⟨γ, ?_, ?_⟩
    · intro t hct
      exact Complex.exp_ne_zero _ (hcrit _ hct)
    · rintro ⟨z, hz⟩
      have hz' : z = 1 ∨ z = -1 := by
        have h0 := hz
        rw [hpc] at h0
        simpa using h0
      rcases hz' with rfl | rfl
      · have hs : (Equiv.swap a a' ⟨1, hz⟩) = a' := Equiv.swap_apply_left a a'
        have hy : (Equiv.swap a a' ⟨1, hz⟩).1 = -1 := by rw [hs]
        refine ⟨Γ0.cast rfl hy, fun t => ?_⟩
        simp only [Path.cast_coe, hpc, eval_pow, eval_X]
        exact hsq t
      · have hs : (Equiv.swap a a' ⟨-1, hz⟩) = a := Equiv.swap_apply_right a a'
        have hy : (Equiv.swap a a' ⟨-1, hz⟩).1 = 1 := by rw [hs]
        refine ⟨Γ1.cast rfl hy, fun t => ?_⟩
        simp only [Path.cast_coe, hpc, eval_pow, eval_X]
        show (-Complex.exp (Real.pi * Complex.I * ((t : ℝ) : ℂ))) ^ 2 =
          Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ))
        rw [neg_sq]
        exact hsq t
  have hmem : Equiv.swap a a' ∈ monodromyGroup (X ^ 2) 1 := Subgroup.subset_closure hσ
  have h1' : (⟨Equiv.swap a a', hmem⟩ : monodromyGroup (X ^ 2) 1) = 1 :=
    e.injective (Subsingleton.elim _ _)
  have hσ1 : Equiv.swap a a' = 1 := congrArg Subtype.val h1'
  have h2 : Equiv.swap a a' a = a := by rw [hσ1]; rfl
  rw [Equiv.swap_apply_left] at h2
  exact hne h2.symm
