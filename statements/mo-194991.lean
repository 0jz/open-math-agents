import Mathlib

/-!
# Progressive measurability and functional composition

Source: https://mathoverflow.net/questions/194991
Credit: @bufoproover

Let `X` be a progressively measurable process taking values in `ℝ^d`.
The question asks for sufficient conditions on
`f : ℝ^d × [0,∞) × Ω → ℝ` for the process
`(t, ω) ↦ f (X t ω) t ω` to be progressively measurable.

The post proposes continuity of `x ↦ f x t ω` for every `(t, ω)` in
`[0,T] × Ω`. As noted in the source discussion, continuity alone is
insufficient: `f` can be constant in `x` and still define a nonprogressive
process. The sufficient condition stated here is that these spatial sections
are continuous and that, for every fixed `x`, the process
`(t, ω) ↦ f x t ω` is progressively measurable.

The dimension `d` is a natural number, with coordinates indexed by `Fin d`.
Time ranges over the nonnegative reals, and `T` ranges over all finite
nonnegative horizons. Both endpoints of `[0,T]` are included. Progressive
measurability means that the restriction to `[0,T] × Ω` is measurable for
every `T`, using the product of the Borel σ-algebra on `[0,T]` and the
filtration σ-algebra at `T`, and the Borel σ-algebra on the target. The
conclusion concerns the given composition itself, not a modification of it.
-/

namespace OMA.S_mo_194991

open MeasureTheory

variable {Ω : Type*} [m : MeasurableSpace Ω]

theorem main :
    ∀ (d : ℕ) (ℱ : Filtration NNReal m)
      (X : NNReal → Ω → EuclideanSpace ℝ (Fin d))
      (f : EuclideanSpace ℝ (Fin d) → NNReal → Ω → ℝ),
      IsProgressive ℱ X →
      (∀ (T t : NNReal), t ≤ T → ∀ ω : Ω,
        Continuous (fun x : EuclideanSpace ℝ (Fin d) => f x t ω)) →
      (∀ x : EuclideanSpace ℝ (Fin d), IsProgressive ℱ (f x)) →
      IsProgressive ℱ (fun t ω => f (X t ω) t ω) := by
  sorry

end OMA.S_mo_194991
