import OMAStatements.S_mo_414620
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_414620.main := by
  intro k n μ _ φ hφ U _ _ hU
  constructor
  · intro h
    by_contra hk
    have hne : NeZero k := ⟨hk⟩
    have hb : (fun _ : Fin k => (1 : ℝ)) ≠ (fun _ : Fin k => (0 : ℝ)) := by
      intro e
      have h01 := congrFun e 0
      simp at h01
    have hμ : OMA.S_mo_414620.InFamily μ φ U μ := by
      refine ⟨inferInstance, 1, one_pos, 0, hU, ?_⟩
      have h1 : (fun ω : Fin k → ℝ =>
          ENNReal.ofReal (1 * Real.exp (-∑ i, (0 : Fin n → ℝ) i * φ i ω))) = 1 := by
        funext ω
        simp
      unfold OMA.S_mo_414620.exponentialTilt
      rw [h1, withDensity_one]
    obtain ⟨-, C1, hC1, x1, -, e1⟩ := h μ hμ 0 (fun _ => 0)
    obtain ⟨-, C2, hC2, x2, -, e2⟩ := h μ hμ 0 (fun _ => 1)
    have key : ∀ (C : ℝ) (x : Fin n → ℝ),
        OMA.S_mo_414620.exponentialTilt μ φ C x {fun _ : Fin k => (1 : ℝ)} =
          ENNReal.ofReal (C * Real.exp (-∑ i, x i * φ i (fun _ => 1))) *
            μ {fun _ : Fin k => (1 : ℝ)} := by
      intro C x
      unfold OMA.S_mo_414620.exponentialTilt
      rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton]
    have m1 : (μ.map (fun x => (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) x + (fun _ => (0 : ℝ))))
        {fun _ : Fin k => (1 : ℝ)} = 0 := by
      have hc : (fun x : Fin k → ℝ => (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) x +
          (fun _ => (0 : ℝ))) = fun _ => (fun _ => (0 : ℝ)) := by
        funext x; simp
      rw [hc, Measure.map_const]
      simp [hb]
    have m2 : (μ.map (fun x => (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) x + (fun _ => (1 : ℝ))))
        {fun _ : Fin k => (1 : ℝ)} = 1 := by
      have hc : (fun x : Fin k → ℝ => (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) x +
          (fun _ => (1 : ℝ))) = fun _ => (fun _ => (1 : ℝ)) := by
        funext x; simp
      rw [hc, Measure.map_const]
      simp
    rw [e1, key] at m1
    rw [e2, key] at m2
    have hpos : ENNReal.ofReal (C1 * Real.exp (-∑ i, x1 i * φ i (fun _ => 1))) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      positivity
    have hz : μ {fun _ : Fin k => (1 : ℝ)} = 0 := by
      rcases mul_eq_zero.1 m1 with h' | h'
      · exact absurd h' hpos
      · exact h'
    rw [hz, mul_zero] at m2
    exact zero_ne_one m2
  · rintro rfl ν hν A b
    have hid : (fun x : Fin 0 → ℝ => A x + b) = id := by
      funext x
      exact Subsingleton.elim _ _
    rw [hid, Measure.map_id]
    exact hν
