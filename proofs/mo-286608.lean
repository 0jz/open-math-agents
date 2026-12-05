import OMAStatements.S_mo_286608
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_286608.main := by
  intro n A hA t ht
  have htr : t ∈ Set.range hA.eigenvalues := by
    rcases ht with h | h
    · exact h.1
    · exact h.1
  obtain ⟨j, hj⟩ := htr
  have hex : ∃ u : Fin (n + 1) → ℂ, u ≠ 0 ∧ A *ᵥ u = (t : ℂ) • u := by
    refine ⟨⇑(hA.eigenvectorBasis j), ?_, ?_⟩
    · intro h0
      have hn : hA.eigenvectorBasis j ≠ 0 := hA.eigenvectorBasis.orthonormal.ne_zero j
      apply hn
      ext i
      simpa using congrFun h0 i
    · rw [hA.mulVec_eigenvectorBasis j, hj]
      ext i
      simp
  constructor
  · intro hflat
    obtain ⟨u, hu0, hAu⟩ := hex
    have hfu : ∀ i k, ‖u i‖ = ‖u k‖ := hflat u hu0 hAu
    have hu00 : u 0 ≠ 0 := by
      intro h00
      apply hu0
      funext i
      have h := hfu i 0
      rw [h00, norm_zero, norm_eq_zero] at h
      exact h
    refine ⟨(u 0)⁻¹ • u, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.mulVec_smul, hAu, smul_comm]
    · simp [hu00]
    · intro i
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, hfu i 0]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu00)
    · intro w hw hw0
      by_contra hne
      have hd : w - (u 0)⁻¹ • u ≠ 0 := sub_ne_zero.mpr hne
      have hAd : A *ᵥ (w - (u 0)⁻¹ • u) = (t : ℂ) • (w - (u 0)⁻¹ • u) := by
        rw [Matrix.mulVec_sub, hw, Matrix.mulVec_smul, hAu, smul_sub, smul_comm]
      have hfd : ∀ i k, ‖(w - (u 0)⁻¹ • u) i‖ = ‖(w - (u 0)⁻¹ • u) k‖ := hflat _ hd hAd
      apply hd
      funext i
      have h := hfd i 0
      have h0 : (w - (u 0)⁻¹ • u) 0 = 0 := by simp [hw0, hu00]
      rw [h0, norm_zero, norm_eq_zero] at h
      exact h
  · rintro ⟨v, hAv, hv0, hv1, huniq⟩ w hw hAw
    show ∀ i k, ‖w i‖ = ‖w k‖
    by_cases hw0 : w 0 = 0
    · exfalso
      have h : v + w = v :=
        huniq (v + w) (by rw [Matrix.mulVec_add, hAv, hAw, smul_add]) (by simp [hv0, hw0])
      exact hw (by simpa using h)
    · have h : (w 0)⁻¹ • w = v :=
        huniq _ (by rw [Matrix.mulVec_smul, hAw, smul_comm]) (by simp [hw0])
      have hi : w = w 0 • v := by
        rw [← h, smul_smul, mul_inv_cancel₀ hw0, one_smul]
      intro i k
      rw [hi]
      simp [hv1]
