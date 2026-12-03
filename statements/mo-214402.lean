import Mathlib

/-!
# An abstract Wiener space containing the half-Hölder functions

Source: https://mathoverflow.net/questions/214402

We use the centered real abstract Wiener space convention. The image of the
Hilbert space is dense in the Banach space, and every continuous linear
functional has its canonical Gaussian law. Its variance is the squared dual
norm of its restriction to the Hilbert space.

The function space is realized in Lebesgue-measurable functions modulo equality
almost everywhere on the given set. Restricting ambient measure lets us state
the question for a bounded subset without imposing an open-boundary condition.
-/

namespace OMA.S_mo_214402

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure WienerFunctionSpace (d : ℕ) (Ω : Set (Ambient d)) where
  H : Type
  W : Type
  [normH : NormedAddCommGroup H]
  [innerH : InnerProductSpace ℝ H]
  [completeH : CompleteSpace H]
  [separableH : TopologicalSpace.SeparableSpace H]
  [normW : NormedAddCommGroup W]
  [linearW : NormedSpace ℝ W]
  [completeW : CompleteSpace W]
  [measurableW : MeasurableSpace W]
  [borelW : BorelSpace W]
  inclusion : H →L[ℝ] W
  injective_inclusion : Function.Injective inclusion
  dense_inclusion : DenseRange inclusion
  μ : Measure W
  probability : IsProbabilityMeasure μ
  gaussian_law : ∀ φ : W →L[ℝ] ℝ, μ.map φ = gaussianReal 0 (‖φ.comp inclusion‖₊ ^ 2)
  realize : W →ₗ[ℝ] (Ambient d →ₘ[volume.restrict Ω] ℝ)
  faithful : Function.Injective realize
  norm_to_measure : ∀ (u : ℕ → W) (w : W), Tendsto u atTop (𝓝 w) →
    TendstoInMeasure (volume.restrict Ω) (fun n x => realize (u n) x) atTop (fun x => realize w x)
  contains_holder : ∀ f : Ambient d → ℝ, (∃ C : ℝ≥0, HolderOnWith C (1 / 2) f Ω) →
    ∃ h : H, ∀ᵐ x ∂(volume : Measure (Ambient d)), x ∈ Ω → realize (inclusion h) x = f x

theorem main : ∀ (d : ℕ) (Ω : Set (Ambient d)), Bornology.IsBounded Ω →
    Nonempty (WienerFunctionSpace d Ω) := by
  sorry

end OMA.S_mo_214402
