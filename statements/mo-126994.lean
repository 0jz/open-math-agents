import Mathlib

/-!
# Beck-Chevalley for measures?

Source: https://mathoverflow.net/questions/126994
Credit: @bufoproover

Let Meas be the category of sets equipped with σ-algebras and functions whose
inverse images of measurable sets are measurable. On each object take all
countably additive measures with values in the extended nonnegative reals,
ordered by comparison on every measurable subset. For a measurable map
`f : X ⟶ Y`, the pushforward `f_* μ` assigns to a measurable set in `Y`
the `μ`-measure of its inverse image.

Does every such pushforward have a left adjoint `L f`? This means that
`L f ν ≤ μ` if and only if `ν ≤ f_* μ`, for every measure `ν` on `Y` and
every measure `μ` on `X`. The post suggests a limsup of `ν(V)` over measurable
subsets `V` of `f(U)` as a candidate value at a measurable set `U`; the
existence question asks for an adjoint, not for that particular formula.

Do these adjoints satisfy Beck–Chevalley? For every pullback square in Meas
with projections `p : P ⟶ X` and `q : P ⟶ Y` over `f : X ⟶ Z` and
`g : Y ⟶ Z`, this means that `L g (f_* μ) = q_* (L p μ)` for every measure
`μ` on `X`. In the measure posets, invertibility of the comparison means
equality. The separate request for a reference on Meas and its finite limits
is bibliographic.
-/

namespace OMA.S_mo_126994

open CategoryTheory MeasureTheory

noncomputable def pushforward {X Y : MeasCat} (f : X ⟶ Y) :
    Measure X → Measure Y :=
  Measure.map (fun x : X => (f x : Y))

theorem main :
    ∃ L : (X Y : MeasCat) → (X ⟶ Y) → Measure Y → Measure X,
      (∀ (X Y : MeasCat) (f : X ⟶ Y),
        GaloisConnection (L X Y f) (pushforward f)) ∧
      (∀ (P X Y Z : MeasCat) (p : P ⟶ X) (q : P ⟶ Y)
        (f : X ⟶ Z) (g : Y ⟶ Z), IsPullback p q f g →
        ∀ μ : Measure X, L Y Z g (pushforward f μ) = pushforward q (L P X p μ)) := by
  sorry

end OMA.S_mo_126994
