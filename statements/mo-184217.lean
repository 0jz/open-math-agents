import Mathlib

/-!
# Asymptotic results for functions of order statistics

Source: https://mathoverflow.net/questions/184217
Credit: @bufoproover

For each sample size n ≥ 3, let c₁, …, cₙ be independent real random
variables with a common law giving full mass to the interval [a, b], where
a > 0. The law, its cdf F, and its pdf f are fixed as n varies. Use a
nonnegative Borel measurable representative of the density. The quotient
F/f is taken to be defined and nondecreasing on [a, b], including both
endpoints, so the representative is positive there.

Let c₍ᵢ₎ be the i-th smallest sample value, counting ties with multiplicity
and numbering from one. Fix 0 < θ < 1 and r > b + F(b)/f(b). Define
X = (1 − c₍₃₎/r)² and, for j = 1, 2, set
Sⱼ = 1 − c₍ⱼ₎/r − F(c₍ⱼ₎)/(r f(c₍ⱼ₎)).
Then Y = (1 + θ)S₁²/2 + ((S₂ − θ S₁)⁺)²/(2(1 − θ)), where
x⁺ = max(x, 0).

The author reports having proved E[Y] > E[X] and asks for an analytical
proof of the observed asymptotic closeness: E[Y − X] tends to 0 or
E[Y]/E[X] tends to 1 as the sample size tends to infinity. Closeness here
is expressed by these limits, not by a separate monotonicity assertion.

Expectations are Bochner integrals. The row indexed by k in Lean has
sample size k + 3; indices 0, 1, and 2 in the sorted row denote the first,
second, and third order statistics. No independence between rows is assumed.
-/

namespace OMA.S_mo_184217

open MeasureTheory ProbabilityTheory Filter

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
      (a b θ r : ℝ) (f : ℝ → ℝ)
      (ha : 0 < a) (hsupport : μ (Set.Icc a b) = 1)
      (hf : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
      (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x)
      (hdensity : μ = (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x)))
      (hmono : MonotoneOn (fun x => cdf μ x / f x) (Set.Icc a b))
      (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hr : b + cdf μ b / f b < r)
      (c : (k : ℕ) → Fin (k + 3) → Ω → ℝ)
      (hc : ∀ k i, Measurable (c k i))
      (hindep : ∀ k, iIndepFun (c k) P)
      (hlaw : ∀ k i, HasLaw (c k i) μ P),
      let C (k : ℕ) (i : Fin (k + 3)) (ω : Ω) : ℝ :=
        let v : Fin (k + 3) → ℝ := fun j => c k j ω
        v (Tuple.sort v i)
      let S (x : ℝ) : ℝ := 1 - x / r - cdf μ x / (r * f x)
      let X (k : ℕ) (ω : Ω) : ℝ :=
        (1 - C k ⟨2, by omega⟩ ω / r) ^ 2
      let Y (k : ℕ) (ω : Ω) : ℝ :=
        let s₁ := S (C k ⟨0, by omega⟩ ω)
        let s₂ := S (C k ⟨1, by omega⟩ ω)
        (1 + θ) * s₁ ^ 2 / 2 + (max (s₂ - θ * s₁) 0) ^ 2 / (2 * (1 - θ))
      Tendsto (fun k => ∫ ω, (Y k ω - X k ω) ∂P) atTop (nhds (0 : ℝ)) ∨
        Tendsto (fun k => (∫ ω, Y k ω ∂P) / (∫ ω, X k ω ∂P))
          atTop (nhds (1 : ℝ)) := by
  sorry

end OMA.S_mo_184217
