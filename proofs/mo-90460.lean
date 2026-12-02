import OMAStatements.S_mo_90460
import Mathlib

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90460.main) := by
  rintro ⟨X, mX, ⟨x⟩, h⟩
  let δ : SignedMeasure X := (Measure.dirac x).toSignedMeasure
  have hδ : ∀ U : {U : Set X // MeasurableSet U}, δ U.1 = 0 ∨ δ U.1 = 1 := by
    intro U
    have : δ U.1 = ((Measure.dirac x) U.1).toReal := by
      simp [δ, Measure.toSignedMeasure_apply_measurable U.2, Measure.real]
    rw [this, Measure.dirac_apply' x U.2]
    by_cases hx : x ∈ U.1 <;> simp [hx]
  have hδu : δ Set.univ = 1 := by
    simp [δ, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, Measure.real]
  let g : OMA.S_mo_90460.O X →+* ℝ :=
    (SymmetricAlgebra.lift ((2 : ℝ) • OMA.S_mo_90460.evalLin X Set.univ)).toRingHom
  have hg : g (SymmetricAlgebra.ι ℝ _ δ) = 2 := by
    simp [g, OMA.S_mo_90460.evalLin, hδu]
  have he : ∀ U, OMA.S_mo_90460.e X U (SymmetricAlgebra.ι ℝ _ δ) = δ U.1 := by
    intro U
    simp [OMA.S_mo_90460.e, OMA.S_mo_90460.evalLin]
  rcases h with h | h
  · obtain ⟨U, hU⟩ := h g
    have := he U
    rw [hU, hg] at this
    rcases hδ U with h0 | h0 <;> rw [h0] at this <;> norm_num at this
  · have := h (SymmetricAlgebra.ι ℝ _ δ * SymmetricAlgebra.ι ℝ _ δ) (SymmetricAlgebra.ι ℝ _ δ) (by
      intro U
      rw [map_mul, he U]
      rcases hδ U with h0 | h0 <;> rw [h0] <;> norm_num)
    have h2 := congrArg g this
    rw [map_mul, hg] at h2
    norm_num at h2
