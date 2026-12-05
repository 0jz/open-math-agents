import Mathlib

/-!
# Existence and smoothness of convolutions of distributions in Sobolev spaces

Source: https://mathoverflow.net/questions/171714
Credit: @bufoproover

Let `f ∈ H^{s₁}(ℝⁿ)` and `g ∈ H^{s₂}(ℝⁿ)`, where `s₁` and `s₂` are
arbitrary real numbers. When `s₁ + s₂ ≥ 0`, the convolution is defined
pointwise. What is the best local Sobolev regularity guaranteed for
this convolution, separately from its decay at infinity? Can the
convolution be defined as a distribution regardless of how negative
`s₁ + s₂` is?

The dimension `n` is positive and the coordinates are indexed by
`Fin n`. We use complex scalars, Lebesgue measure, and Mathlib's
Fourier convention with `2π` in the exponential. The inhomogeneous
space `H^s` is parametrized by the `L²` class
`a(ξ) = (1 + ‖ξ‖²)^(s/2) f̂(ξ)`, with the `L²` norm as its Sobolev norm.

A distributional convolution is a jointly continuous complex bilinear
extension of ordinary Schwartz convolution, with values in tempered
distributions equipped with the topology of pointwise convergence on
Schwartz tests. Such an extension exists uniquely for every pair of
indices. When their sum is nonnegative, it agrees with the continuous
pointwise convolution given by the inverse Fourier integral of `f̂ ĝ`.
Membership in `H^t_loc` means that multiplication by every smooth
compactly supported cutoff gives an element of global `H^t`. In the
nonnegative-sum range this local membership holds for all inputs
exactly when `t ≤ s₁ + s₂`. For each pair of indices in that range,
some convolution belongs to no global `H^t` for any real `t`.
-/

namespace OMA.S_mo_171714

open MeasureTheory
open scoped FourierTransform

abbrev Rn (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

abbrev L2 (n : ℕ) : Type := Lp ℂ 2 (volume : Measure (Rn n))

abbrev TD (n : ℕ) : Type := TemperedDistribution (Rn n) ℂ

abbrev ConvolutionMap (n : ℕ) : Type :=
  L2 n →ₗ[ℂ] L2 n →ₗ[ℂ] TD n

noncomputable def sobolevWeight {n : ℕ} (s : ℝ) (ξ : Rn n) : ℂ :=
  Complex.ofReal (Real.rpow (1 + ‖ξ‖ ^ (2 : ℕ)) (s / 2))

def RepresentsFunction {n : ℕ} (u : TD n) (h : Rn n → ℂ) : Prop :=
  ∀ φ : SchwartzMap (Rn n) ℂ,
    Integrable (fun x : Rn n => h x * φ x) volume ∧
      u φ = ∫ x : Rn n, h x * φ x

def IsSchwartzRepresentative {n : ℕ} (s : ℝ) (a : L2 n)
    (φ : SchwartzMap (Rn n) ℂ) : Prop :=
  ∀ᵐ ξ ∂(volume : Measure (Rn n)),
    a ξ = sobolevWeight s ξ *
      (FourierTransform.fourier φ : SchwartzMap (Rn n) ℂ) ξ

def IsConvolution {n : ℕ} (s₁ s₂ : ℝ) (C : ConvolutionMap n) : Prop :=
  Continuous (fun p : L2 n × L2 n => C p.1 p.2) ∧
    ∀ (φ ψ : SchwartzMap (Rn n) ℂ) (a b : L2 n),
      IsSchwartzRepresentative s₁ a φ →
      IsSchwartzRepresentative s₂ b ψ →
      RepresentsFunction (C a b)
        (MeasureTheory.convolution (fun x : Rn n => φ x) (fun x : Rn n => ψ x)
          (ContinuousLinearMap.mul ℂ ℂ) volume)

noncomputable def convolutionSpectrum {n : ℕ} (s₁ s₂ : ℝ) (a b : L2 n) :
    Rn n → ℂ :=
  fun ξ => (sobolevWeight (-s₁) ξ * a ξ) * (sobolevWeight (-s₂) ξ * b ξ)

noncomputable def pointwiseConvolution {n : ℕ} (s₁ s₂ : ℝ) (a b : L2 n) :
    Rn n → ℂ :=
  fun x => (FourierTransform.fourier (convolutionSpectrum s₁ s₂ a b) : Rn n → ℂ) (-x)

def MemGlobalSobolev {n : ℕ} (t : ℝ) (u : TD n) : Prop := by
  first
  | exact TemperedDistribution.MemSobolev t 2 u
  | exact ∃ a : L2 n, RepresentsFunction (FourierTransform.fourier u : TD n)
      (fun ξ : Rn n => sobolevWeight (-t) ξ * a ξ)

def MemLocalSobolev {n : ℕ} (t : ℝ) (h : Rn n → ℂ) : Prop :=
  ∀ χ : SchwartzMap (Rn n) ℂ, HasCompactSupport (fun x : Rn n => χ x) →
    ∃ v : TD n,
      RepresentsFunction v (fun x : Rn n => χ x * h x) ∧ MemGlobalSobolev t v

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (s₁ s₂ : ℝ),
      ∃ C : ConvolutionMap n,
        IsConvolution s₁ s₂ C ∧
        (∀ D : ConvolutionMap n, IsConvolution s₁ s₂ D → D = C) ∧
        (0 ≤ s₁ + s₂ →
          (∀ a b : L2 n,
            Integrable (convolutionSpectrum s₁ s₂ a b) volume ∧
            Continuous (pointwiseConvolution s₁ s₂ a b) ∧
            RepresentsFunction (C a b) (pointwiseConvolution s₁ s₂ a b)) ∧
          (∀ t : ℝ,
            (∀ a b : L2 n, MemLocalSobolev t (pointwiseConvolution s₁ s₂ a b)) ↔
              t ≤ s₁ + s₂) ∧
          (∃ a b : L2 n, ∀ t : ℝ, ¬ MemGlobalSobolev t (C a b))) := by
  sorry

end OMA.S_mo_171714
