import Mathlib

/-!
# The mean of a Borel probability law in a Fréchet space

Source: https://mathoverflow.net/questions/381141

Knowing Bochner integrability in just some defining Banach completions
does not suffice. On C([0,1], ℝ) take the ordinary supremum norm and
the weaker norm p(f) = sup |(1-t) f(t)|. Multiplication by 1-t is
injective by continuity at 1. Its closed image span is the completion
for p. For aₙ = 1 / 2^(n+1), give fₙ(t) = 1/(1-t+aₙ) mass aₙ.
Each p(fₙ) is at most one, while aₙ fₙ(1) = 1 for every n.
Even the continuous linear functional of evaluation at one therefore
has infinite first moment. No Pettis mean exists.

A positive sufficient condition is Bochner integrability in every
coordinate of a defining family of completions. A complete space
embeds as a closed subspace of their product. Integrate each coordinate.
On any finite set of coordinates, the resulting vector lies in the
closure of the projected subspace by the closed convex set theorem for
Bochner means. Every product neighborhood restricts finitely many
coordinates, so the vector of all means belongs to the closed image.
The construction gives a unique mean, also for a random element on
an arbitrary probability space.
-/

noncomputable section
open Set MeasureTheory
namespace OMA.S_mo_381141
abbrev I := Set.Icc (0 : ℝ) 1
abbrev V := C(I, ℝ)

local instance : MeasurableSpace V := borel V
local instance : BorelSpace V := ⟨rfl⟩

/-- Regard T as a map into the Banach completion for the norm ‖T ·‖ when T is injective. -/
def toCompletion (T : V →L[ℝ] V) : V →L[ℝ] (LinearMap.range T.toLinearMap).topologicalClosure :=
  T.codRestrict _ (fun f => Submodule.le_topologicalClosure _ ⟨f,rfl⟩)

theorem main :
    (∃ (ν : Measure V) (T : V →L[ℝ] V) (L : V →L[ℝ] ℝ),
      IsProbabilityMeasure ν ∧ Function.Injective T ∧ (∀ f, ‖T f‖ ≤ ‖f‖) ∧
      DenseRange (toCompletion T) ∧ Integrable (toCompletion T) ν ∧
      ¬ Integrable (id : V → V) ν ∧ ¬ Integrable L ν ∧
      ¬ ∃ b : V, ∀ ℓ : V →L[ℝ] ℝ, Integrable ℓ ν ∧ ℓ b = ∫ f, ℓ f ∂ν) ∧
    (∀ (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
      [∀ n, CompleteSpace (E n)] (X : Type) [AddCommGroup X] [Module ℝ X]
      [UniformSpace X] [CompleteSpace X] (j : X →ₗ[ℝ] (∀ n, E n)),
      IsUniformEmbedding j → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (F : Ω → X), (∀ n, Integrable (fun x => j (F x) n) μ) →
      ∃! b : X, ∀ n, j b n = ∫ x, j (F x) n ∂μ) := by
  sorry
end OMA.S_mo_381141
