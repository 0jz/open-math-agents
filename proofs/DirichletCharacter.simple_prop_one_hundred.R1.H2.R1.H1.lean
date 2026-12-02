import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1

open ZetaZeros Filter Asymptotics

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1.H1 := by
  intro h M _ χ hprim
  let o : ℝ → ℝ := fun T =>
    if N (DirichletCharacter.LFunction χ) T (2 * T) = 0 then 0
    else max 0 (1 - (Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) /
      (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ))
  refine ⟨o, ?_, ?_⟩
  · rw [isLittleO_iff]
    intro c hc
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
    have hk2 : 1 ≤ k + 2 := by omega
    obtain ⟨T₀, hT₀⟩ := h M χ hprim (k + 2) hk2
    rw [eventually_atTop]
    refine ⟨T₀, fun T hT => ?_⟩
    have ho_nonneg : 0 ≤ o T := by
      dsimp only [o]
      split_ifs
      · exact le_rfl
      · exact le_max_left _ _
    have ho_le : o T ≤ c := by
      dsimp only [o]
      split_ifs with hN
      · exact hc.le
      · refine max_le hc.le ?_
        have hN_pos : (0 : ℝ) < (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        have hnat := hT₀ T hT
        have hnat' : (k + 1) * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
            (k + 2) * Nd (DirichletCharacter.LFunction χ) T (2 * T) := by
          simpa using hnat
        have hreal : ((k : ℝ) + 1) * (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) ≤
            ((k : ℝ) + 2) * (Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) := by
          exact_mod_cast hnat'
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hdiv : 1 - (Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) /
            (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) ≤ 1 / ((k : ℝ) + 2) := by
          rw [sub_le_iff_le_add]
          have hmul : (((k : ℝ) + 2) * (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ)) * 1 ≤
              (((k : ℝ) + 2) * (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ)) *
                (1 / ((k : ℝ) + 2) + (Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) /
                  (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ)) := by
            have h2 : (((k : ℝ) + 2) * (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ)) *
                (1 / ((k : ℝ) + 2) + (Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) /
                  (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ)) =
                (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) +
                  ((k : ℝ) + 2) * (Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) := by
              field_simp [hk2_pos.ne', hN_pos.ne']
            rw [h2, mul_one]
            linarith
          exact (mul_le_mul_iff_right₀ (mul_pos hk2_pos hN_pos)).mp hmul
        have hstep : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le hk_pos (by linarith)
        linarith
    simpa [Real.norm_of_nonneg ho_nonneg] using ho_le
  · intro T _
    dsimp only [o]
    split_ifs with hN
    · simp [hN]
    · have hN_pos : (0 : ℝ) < (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      rcases le_total (1 - (Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) /
          (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ)) 0 with hle | hge
      · rw [max_eq_left hle, sub_zero, one_mul]
        have h1 : 1 ≤ (Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) /
            (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) := by linarith
        rwa [one_le_div hN_pos] at h1
      · rw [max_eq_right hge]
        have heq : (1 - (1 - (Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) /
              (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ))) *
            (N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) =
            (Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) := by
          field_simp [hN_pos.ne']
          ring
        exact heq.le
