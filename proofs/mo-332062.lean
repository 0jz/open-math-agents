import OMAStatements.S_mo_332062
import Mathlib

open OMA.S_mo_332062

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332062.main) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨p, hp0, hpi, hnorm⟩ : ∃ p : lp (fun _ : ℕ => ℝ) 1,
      p 0 = 1 ∧ (∀ i, i ≠ 0 → p i = 0) ∧ ‖p‖ = 1 := by
    refine ⟨lp.single 1 0 (1 : ℝ), lp.single_apply_self (E := fun _ : ℕ => ℝ) 1 0 (1 : ℝ),
      fun i hi => lp.single_apply_ne (E := fun _ : ℕ => ℝ) 1 0 (1 : ℝ) hi, ?_⟩
    rw [lp.norm_single (by norm_num)]
    simp
  have hnn : ∀ i, 0 ≤ p i := by
    intro i
    by_cases hi : i = 0
    · rw [hi, hp0]
      norm_num
    · rw [hpi i hi]
  have hanti : Antitone p := by
    intro i j hij
    by_cases hj : j = 0
    · have hi : i = 0 := by omega
      rw [hj, hi]
    · rw [hpi j hj]
      exact hnn i
  have hmain := h p (1 / 2) hnn hanti hnorm (by norm_num) (by norm_num)
  have hphi : phi p (1 / 2) = 0 := by
    unfold phi
    rw [Finset.sum_eq_zero, Real.zero_rpow (by norm_num)]
    intro i hi
    have hi0 : i ≠ 0 := by
      have := (Finset.mem_Ico.1 hi).1
      omega
    rw [hpi i hi0, Real.zero_rpow (by norm_num)]
  rw [hphi, mul_zero] at hmain
  have hK1 : (1 : ℝ) ≤ kFunctional p 1 := by
    unfold kFunctional
    apply le_csInf
    · exact ⟨‖p‖ + 1 * ‖(0 : lp (fun _ : ℕ => ℝ) 2)‖, p, 0, fun i => by simp, rfl⟩
    · rintro v ⟨a, b, hab, rfl⟩
      have h1 := lp.norm_apply_le_norm (by norm_num) a 0
      have h2 := lp.norm_apply_le_norm (by norm_num) b 0
      have h3 := hab 0
      rw [hp0] at h3
      rw [Real.norm_eq_abs] at h1 h2
      have h4 : (1 : ℝ) ≤ |a 0| + |b 0| := by
        calc (1 : ℝ) = |a 0 + b 0| := by rw [h3]; simp
          _ ≤ |a 0| + |b 0| := abs_add_le _ _
      linarith
  have hKle : ∀ t : ℝ, 0 ≤ t → kFunctional p t ≤ t := by
    intro t ht
    unfold kFunctional
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro v ⟨a, b, hab, rfl⟩
      positivity
    · refine ⟨0, lp.single 2 0 (1 : ℝ), ?_, ?_⟩
      · intro i
        by_cases hi : i = 0
        · subst hi
          rw [hp0, lp.single_apply_self]
          simp
        · rw [hpi i hi, lp.single_apply_ne _ _ _ hi]
          simp
      · rw [lp.norm_single (by norm_num)]
        simp
  have hpsi : (1 / 2 : ℝ) ≤ psi p (1 / 2) := by
    unfold psi
    apply le_csInf
    · exact ⟨1, by norm_num, by linarith⟩
    · rintro t ⟨ht0, ht⟩
      have := hKle t ht0
      linarith
  linarith
