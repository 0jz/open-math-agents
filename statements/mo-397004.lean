import Mathlib

/-!
# Length of curves on convex hypersurfaces

Source: https://mathoverflow.net/questions/397004
Credit: @bufoproover

Let `n : ℕ` and let `a ≤ b` be real numbers. Let `γ : [a,b] → ℝⁿ` be a smooth
curve. In Lean, `γ` is represented by a function on `ℝ` that is `C^∞` on
`Set.Icc a b`; its values outside the interval do not enter the statement.

Let `fᵢ : ℝⁿ → ℝ`, indexed by the natural numbers starting at zero, be convex
functions converging to `f : ℝⁿ → ℝ` uniformly on every compact subset of `ℝⁿ`.
This convergence is expressed by `TendstoLocallyUniformly` on Euclidean space.

The lift of `γ` to the graph of `f` is `γ̂(t) = (γ(t), f(γ(t)))` in `ℝⁿ⁺¹`,
and `γ̂ᵢ` is the analogous lift to the graph of `fᵢ`. Coordinates are indexed by
`Fin n` and `Fin (n + 1)`, with the graph height appended as the last coordinate.
Length is the total variation `eVariationOn` over `Set.Icc a b`, measured with
Euclidean distance and valued in the extended nonnegative reals.

Must the lengths of `γ̂ᵢ` converge to the length of `γ̂` as `i` tends to infinity?
The statement below asserts that they do.
-/

namespace OMA.S_mo_397004

open Filter
open scoped ContDiff

def graphLift {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2
    (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) (WithLp.ofLp (γ t)) (f (γ t)))

theorem main :
    ∀ (n : ℕ) (a b : ℝ), a ≤ b →
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n))
        (F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
        (f : EuclideanSpace ℝ (Fin n) → ℝ),
        ContDiffOn ℝ ∞ γ (Set.Icc a b) →
        (∀ i : ℕ, ConvexOn ℝ Set.univ (F i)) →
        TendstoLocallyUniformly F f atTop →
        Tendsto (fun i => eVariationOn (graphLift γ (F i)) (Set.Icc a b))
          atTop (nhds (eVariationOn (graphLift γ f) (Set.Icc a b))) := by
  sorry

end OMA.S_mo_397004
