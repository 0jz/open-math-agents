import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Equality in Riesz rearrangement with a signed radially decreasing kernel

Source: https://mathoverflow.net/questions/390230
Credit: @gearashi

The question retains the standard nondegeneracy assumptions for the two
nonnegative factors: each has positive mass on a set of positive measure and
its positive superlevel sets have finite measure. Both interaction integrals
are finite Lebesgue integrals. The radial kernel is strictly decreasing at
positive radii and may have either sign, as for the example −log r.
Its value at the origin affects only the measure-zero diagonal.

We specify symmetric decreasing rearrangement by radial monotonicity and
equality of level-set measures, which determine the rearrangement almost
everywhere. Both translations in the conclusion use the same vector.
-/

namespace OMA.S_mo_390230

open MeasureTheory Set

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

def admissible (f : E n → ℝ) : Prop :=
  AEMeasurable f volume ∧ (∀ᵐ x ∂volume, 0 ≤ f x) ∧
    0 < volume {x | 0 < f x} ∧ ∀ t : ℝ, 0 < t → volume {x | t < f x} < ⊤

def isRearrangement (f F : E n → ℝ) : Prop :=
  AEMeasurable F volume ∧ (∀ᵐ x ∂volume, 0 ≤ F x) ∧
    (∃ profile : ℝ → ℝ, AntitoneOn profile (Ioi 0) ∧
      ∀ᵐ x ∂volume, F x = profile ‖x‖) ∧
    ∀ t : ℝ, 0 < t → volume {x | t < F x} = volume {x | t < f x}

noncomputable def interaction (f h : E n → ℝ) (k : ℝ → ℝ) (p : E n × E n) : ℝ :=
  f p.1 * k ‖p.1 - p.2‖ * h p.2

theorem main : ∀ (n : ℕ), 0 < n → ∀ (f h F H : E n → ℝ) (k : ℝ → ℝ),
    admissible f → admissible h → isRearrangement f F → isRearrangement h H →
    StrictAntiOn k (Ioi 0) → Integrable (interaction f h k) (volume.prod volume) →
    Integrable (interaction F H k) (volume.prod volume) →
    ((∫ p, interaction f h k p ∂volume.prod volume) =
      (∫ p, interaction F H k p ∂volume.prod volume) ↔
      ∃ a : E n, (∀ᵐ x ∂volume, f x = F (x - a)) ∧
        (∀ᵐ x ∂volume, h x = H (x - a))) := by
  sorry

end OMA.S_mo_390230
