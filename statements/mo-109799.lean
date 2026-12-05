import Mathlib

/-!
# Measuring almost-critical values of smooth functions.

Source: https://mathoverflow.net/questions/109799
Credit: @bufoproover

Let `X` be a compact smooth embedded submanifold of `ℝⁿ`, without boundary,
and let `f : X → ℝ` be smooth. The ambient and manifold dimensions are
arbitrary natural numbers. Write `g(x)` for the norm of the gradient of
`f` at `x`, equivalently the operator norm of its differential when the
tangent space is given the norm induced by the Euclidean embedding.
A point is critical when `g(x) = 0`, and its image is a critical value.
Sard's theorem says that the set of critical values has Lebesgue measure zero.

For each real `ε ≥ 0`, let `M_f(ε)` be the Lebesgue measure of the set of
real values `p` for which there is at least one `x : X` with `f(x) = p`
and `g(x) < ε`. The inequality is strict, including at `ε = 0`, where
`M_f(0) = 0`. These measures are finite and are taken as real numbers.

Which smooth functions make `M_f` continuous on `[0, ∞)`, and in
particular is it continuous from the right at zero? The classification
is that `M_f` is continuous on `[0, ∞)` if and only if, for every real
`t > 0`, the set of values `p` whose nonempty fiber has minimum gradient
norm exactly `t` has Lebesgue measure zero. Right continuity at zero
holds for every such `f`. For the question of bounding the measure by a
continuous function of `ε` near zero, the bound may depend on `f` and
is required to majorize `M_f` on `[0, ∞)` and vanish at zero.
-/

namespace OMA.S_mo_109799

open scoped Manifold ContDiff

noncomputable def gradientNorm {n : ℕ} (d : ℕ)
    {X : Set (EuclideanSpace ℝ (Fin n))}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    (f : X → ℝ) (x : X) : ℝ :=
  sSup {r : ℝ | ∃ v : TangentSpace (𝓡 d) x,
    let a : EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡 d) (𝓡 n) (Subtype.val : X → EuclideanSpace ℝ (Fin n)) x v
    let b : ℝ := mfderiv (𝓡 d) 𝓘(ℝ, ℝ) f x v
    ‖a‖ ≤ 1 ∧ r = ‖b‖}

noncomputable def almostCriticalMeasure {n : ℕ} (d : ℕ)
    {X : Set (EuclideanSpace ℝ (Fin n))}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    (f : X → ℝ) (ε : ℝ) : ℝ :=
  (MeasureTheory.volume (f '' {x | gradientNorm d f x < ε})).toReal

theorem main :
    ∀ (n d : ℕ) (X : Set (EuclideanSpace ℝ (Fin n)))
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [IsManifold (𝓡 d) ∞ X],
      IsCompact X →
      Manifold.IsSmoothEmbedding (𝓡 d) (𝓡 n) ∞
        (Subtype.val : X → EuclideanSpace ℝ (Fin n)) →
      ∀ f : X → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f →
        ContinuousWithinAt (almostCriticalMeasure d f) (Set.Ici 0) 0 ∧
        (ContinuousOn (almostCriticalMeasure d f) (Set.Ici 0) ↔
          ∀ t : ℝ, 0 < t →
            MeasureTheory.volume
              {p : ℝ | IsLeast (gradientNorm d f '' {x : X | f x = p}) t} = 0) ∧
        (∃ B : ℝ → ℝ, ContinuousOn B (Set.Ici 0) ∧ B 0 = 0 ∧
          ∀ ε : ℝ, 0 ≤ ε → almostCriticalMeasure d f ε ≤ B ε) := by
  sorry

end OMA.S_mo_109799
