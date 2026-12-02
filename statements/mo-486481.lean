import Mathlib
/-! # Generalized real method of interpolation for Orlicz spaces
https://mathoverflow.net/questions/486481 -/
namespace OMA.S_mo_486481
open MeasureTheory Set
open scoped ENNReal
noncomputable def K (t : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨅ (g : ℝ → ℝ) (_ : AEStronglyMeasurable g volume), eLpNorm g 2 volume + ENNReal.ofReal t * eLpNorm (f - g) 4 volume
noncomputable def RealSpace (ρ : ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧ (∫⁻ t in Ioi (0:ℝ), (K t f / ENNReal.ofReal (ρ t)) ^ 4 / ENNReal.ofReal t) < ∞
noncomputable def A (x u : ℝ) : ℝ := if 0 < x then u^4 else u^2
noncomputable def Orlicz (f : ℝ → ℝ) : Prop := AEStronglyMeasurable f volume ∧ ∃ c : ℝ, 0 < c ∧ Integrable (fun x => A x (|f x| / c)) volume
theorem main : ¬ ∃ ρ : ℝ → ℝ, (∀ t > 0, 0 < ρ t) ∧ ∀ f, RealSpace ρ f ↔ Orlicz f := by sorry
end OMA.S_mo_486481
