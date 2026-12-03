import OMAStatements.S_mo_407804
import Mathlib

open MeasureTheory SchwartzMap

theorem OMA.solution : type_of% @OMA.S_mo_407804.main := by
  intro Ω H _ μ _ _ _ d j Φ f hf hΦ
  letI : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
  have hp (φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
      j (∫ ω, f ω ∂μ) φ = ∫ ω, Φ ω φ ∂μ := by
    let L := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).comp j
    change L (∫ ω, f ω ∂μ) = _
    rw [← L.integral_comp_comm hf]
    apply integral_congr_ae
    filter_upwards [hΦ] with ω hω
    change j (f ω) φ = Φ ω φ
    rw [hω]
  refine ⟨j (∫ ω, f ω ∂μ), hp, ?_⟩
  intro T hT
  apply ContinuousLinearMap.ext
  intro φ
  exact (hT φ).trans (hp φ).symm
