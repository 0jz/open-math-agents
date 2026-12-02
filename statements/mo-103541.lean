import Mathlib

/-!
# Recovering full regularity by energy method in the heat equation

Source: https://mathoverflow.net/questions/103541
Credit: @bufoproover

Consider the heat equation u_t = u_xx + f on the circle over a finite time
interval. Duhamel's principle gives u ∈ L∞ H² when the initial condition is
smooth and f ∈ L∞ Hˢ for some s > 0. Can one recover this conclusion by the
energy method? The direct estimate on the energy of the second spatial
derivative pairs the first derivative of f with the third derivative of u
after integration by parts, and thus appears to require f ∈ H¹ rather than
allowing any s > 0. All norms in this energy calculation are L² norms.

Use the circle ℝ/(2πℤ) with normalized Haar measure and the time interval
[0,T] for any real T > 0. Time essential suprema and almost-everywhere
conditions use Lebesgue measure restricted to (0,T). Spatial Sobolev
membership is expressed by the Fourier coefficients indexed by all integers
k, including zero, using the squared norm with weights (1 + k²)^s.
Time measurability of the forcing is expressed coefficientwise. Real-valued
data have conjugate-symmetric coefficients, almost everywhere in time for
the forcing. The initial datum is smooth on its periodic lift to ℝ.
A solution has absolutely continuous coefficients on [0,T], satisfies
the Fourier-mode heat equations almost everywhere in time, and matches the
Fourier coefficients of the initial datum at time zero.

The affirmative answer is stated as an energy reduction. The mode equations
imply the energy inequalities on the bands 2^j ≤ |k| < 2^(j+1), for every
natural j starting at zero, with a separate equation for the mean. These
inequalities and the mean equation already suffice for the essential
L∞ H² bound under the stated data assumptions.
-/

namespace OMA.S_mo_103541

open MeasureTheory
open scoped BigOperators ContDiff ENNReal

noncomputable def timeMeasure (T : ℝ) : Measure ℝ :=
  volume.restrict (Set.Ioo 0 T)

noncomputable def initialMode (g : AddCircle (2 * Real.pi) → ℝ) (k : ℤ) : ℂ :=
  letI : Fact (0 < (2 : ℝ) * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  fourierCoeff (fun x => (g x : ℂ)) k

noncomputable def sobolevNormSq (s : ℝ) (a : ℤ → ℂ) : ℝ≥0∞ :=
  ∑' k : ℤ, ENNReal.ofReal (Real.rpow (1 + (k : ℝ) ^ (2 : ℕ)) s * ‖a k‖ ^ (2 : ℕ))

def FourierHeatEquation (T : ℝ) (u f : ℝ → ℤ → ℂ) : Prop :=
  ∀ k : ℤ,
    AbsolutelyContinuousOnInterval (fun t => u t k) 0 T ∧
      ∀ᵐ t ∂(timeMeasure T),
        HasDerivAt (fun r => u r k)
          (-((k : ℂ) ^ (2 : ℕ)) * u t k + f t k) t

noncomputable def bandEnergy (j : ℕ) (a : ℤ → ℂ) : ℝ :=
  (Finset.Ico ((2 : ℕ) ^ j) ((2 : ℕ) ^ (j + 1))).sum
    (fun n => ‖a (n : ℤ)‖ ^ (2 : ℕ) + ‖a (-(n : ℤ))‖ ^ (2 : ℕ))

def BandEnergyInequalities (T : ℝ) (u f : ℝ → ℤ → ℂ) : Prop :=
  (AbsolutelyContinuousOnInterval (fun t => u t 0) 0 T ∧
    (∀ᵐ t ∂(timeMeasure T), HasDerivAt (fun r => u r 0) (f t 0) t)) ∧
  ∀ j : ℕ,
    AbsolutelyContinuousOnInterval (fun t => bandEnergy j (u t)) 0 T ∧
      ∀ᵐ t ∂(timeMeasure T),
        ∃ d : ℝ,
          HasDerivAt (fun r => bandEnergy j (u r)) d t ∧
            d + ((2 : ℝ) ^ j) ^ (2 : ℕ) * bandEnergy j (u t) ≤
              bandEnergy j (f t) / ((2 : ℝ) ^ j) ^ (2 : ℕ)

theorem main :
    ∀ (T : ℝ), 0 < T →
    ∀ (g : AddCircle (2 * Real.pi) → ℝ) (u f : ℝ → ℤ → ℂ),
      ContDiff ℝ ∞ (fun x : ℝ => g (x : AddCircle (2 * Real.pi))) →
      (∀ k : ℤ, u 0 k = initialMode g k) →
      (∀ t ∈ Set.Icc 0 T, ∀ k : ℤ, u t (-k) = star (u t k)) →
      (∀ k : ℤ, AEStronglyMeasurable (fun t => f t k) (timeMeasure T)) →
      (∀ᵐ t ∂(timeMeasure T), ∀ k : ℤ, f t (-k) = star (f t k)) →
      (∃ s : ℝ, 0 < s ∧ essSup (fun t => sobolevNormSq s (f t)) (timeMeasure T) < ⊤) →
      (FourierHeatEquation T u f → BandEnergyInequalities T u f) ∧
      (BandEnergyInequalities T u f →
        essSup (fun t => sobolevNormSq 2 (u t)) (timeMeasure T) < ⊤) := by
  sorry

end OMA.S_mo_103541
