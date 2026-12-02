import Mathlib

/-!
# Fourier : from analyticity to exponential decay ; what prevents optimal decay ?

Source: https://mathoverflow.net/questions/133632
Credit: @bufoproover

Let T be a tempered distribution on ℝ whose Fourier transform extends analytically
to the open strip |Im z| < a for some real a > 0. Suppose the extension is
Lebesgue integrable on each horizontal slice ℝ + iη with |η| < a, and for every
0 < b < a the integrals of its modulus over the slices with |η| < b have a finite
common upper bound. Reed and Simon's theorem gives a bounded continuous
representative f of T and, for every 0 < b < a, a constant C_b ≥ 0 with
|f(x)| ≤ C_b exp(-b |x|) for all real x.

Can these constants be forced to diverge as b approaches a from below? A
solution is an example for which, for every real M, every admissible C_b exceeds
M once b is sufficiently close to a from below. Equivalently, no finite constant
works at b = a.

We use the Fourier kernel exp(-i x ξ), with no prefactor. Thus if F is the
analytic extension, the real-axis function representing Mathlib's Fourier
transform of T is ξ ↦ F(2πξ). A function represents a distribution if pairing it
with each complex-valued Schwartz test function gives the Lebesgue integral of
their product, without conjugation. Each slice is integrated in its real
coordinate against Lebesgue measure.
-/

namespace OMA.S_mo_133632

open MeasureTheory

def Represents (T : TemperedDistribution ℝ ℂ) (f : ℝ → ℂ) : Prop :=
  ∀ φ : SchwartzMap ℝ ℂ,
    Integrable (fun x : ℝ => f x * φ x) ∧
    T φ = (∫ x : ℝ, f x * φ x)

noncomputable def horizontalSlice (F : ℂ → ℂ) (η : ℝ) (ξ : ℝ) : ℂ :=
  F ((ξ : ℂ) + (η : ℂ) * Complex.I)

def DecayBound (f : ℝ → ℂ) (b C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-b * |x|)

theorem main :
    ∃ (a : ℝ) (T : TemperedDistribution ℝ ℂ) (F : ℂ → ℂ) (f : ℝ → ℂ),
      0 < a ∧
      AnalyticOnNhd ℂ F {z : ℂ | |z.im| < a} ∧
      Represents (FourierTransform.fourier T)
        (fun ξ : ℝ => F (Complex.ofReal (2 * Real.pi * ξ))) ∧
      (∀ η : ℝ, |η| < a → Integrable (horizontalSlice F η)) ∧
      (∀ b : ℝ, 0 < b → b < a → ∃ K : ℝ,
        ∀ η : ℝ, |η| < b → (∫ ξ : ℝ, ‖horizontalSlice F η ξ‖) ≤ K) ∧
      Represents T f ∧ Continuous f ∧ Bornology.IsBounded (Set.range f) ∧
      (∀ b : ℝ, 0 < b → b < a → ∃ C : ℝ, DecayBound f b C) ∧
      (∀ M : ℝ, ∃ ε : ℝ, 0 < ε ∧
        ∀ b : ℝ, 0 < b → b < a → a - ε < b →
          ∀ C : ℝ, DecayBound f b C → M < C) := by
  sorry

end OMA.S_mo_133632
