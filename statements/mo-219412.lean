import Mathlib

/-!
# elliptic regularity of Neumann problem on Square

Source: https://mathoverflow.net/questions/219412/elliptic-regularity-of-neumann-problem-on-square
Credit: @bufoproover

Let Ω = (0,1) × (0,1) and consider
−uₓₓ − uᵧᵧ + a(x)uₓ + b(y)uᵧ + u = f(x,y) in Ω,
with homogeneous Neumann data ∂νu = 0 on ∂Ω. Assume a and b are smooth
on (0,1), with no regularity at the endpoints assumed. For 0 < α < 1,
assume f is α-Hölder on Ω with a single constant for all pairs of points.

Here a variational solution u ∈ H¹(Ω) is a real-valued L² function with
weak partial derivatives gₓ and gᵧ in L², defined by integration by parts
against smooth tests compactly supported in Ω in the directions (1,0)
and (0,1). The sum a(x)gₓ + b(y)gᵧ is required to be integrable. The
equation and the zero Neumann data are imposed together by
∫Ω [gₓ φₓ + gᵧ φᵧ + (a(x)gₓ + b(y)gᵧ + u)φ] = ∫Ω fφ
for every smooth real-valued φ on ℝ², with no vanishing condition at the
boundary. Integrals and almost-everywhere equality use Lebesgue measure
restricted to Ω.

The source proposes, via even reflection of u and odd reflection of the
drift coefficients, that every such solution lies in C^{2,α} on the
closed square, including its corners. This means that u has an
almost-everywhere equal representative that is C² within the closed
square, with second derivative extending from Ω to an α-Hölder second
derivative on the closed square, for the same α as for f.
-/

namespace OMA.S_mo_219412

open Set MeasureTheory Filter
open scoped ContDiff NNReal

abbrev Plane := ℝ × ℝ

def square : Set Plane :=
  Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

noncomputable def squareMeasure : Measure Plane :=
  volume.restrict square

def IsWeakPartial (u g : Plane → ℝ) (e : Plane) : Prop :=
  ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ square →
    (∫ z, g z * φ z ∂squareMeasure) =
      -(∫ z, u z * (fderiv ℝ φ z) e ∂squareMeasure)

def IsWeakNeumannSolution (a b : ℝ → ℝ) (f u : Plane → ℝ) : Prop :=
  MemLp u 2 squareMeasure ∧
    ∃ gx gy : Plane → ℝ,
      MemLp gx 2 squareMeasure ∧ MemLp gy 2 squareMeasure ∧
      IsWeakPartial u gx (1, 0) ∧ IsWeakPartial u gy (0, 1) ∧
      Integrable (fun z => a z.1 * gx z + b z.2 * gy z) squareMeasure ∧
      ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ →
        (∫ z, (gx z * (fderiv ℝ φ z) (1, 0) +
          gy z * (fderiv ℝ φ z) (0, 1) +
          (a z.1 * gx z + b z.2 * gy z + u z) * φ z) ∂squareMeasure) =
          (∫ z, f z * φ z ∂squareMeasure)

theorem main :
    ∀ (α : ℝ≥0) (a b : ℝ → ℝ) (f u : Plane → ℝ),
      0 < α → α < 1 →
      ContDiffOn ℝ ∞ a (Ioo 0 1) →
      ContDiffOn ℝ ∞ b (Ioo 0 1) →
      (∃ C : ℝ≥0, HolderOnWith C α f square) →
      IsWeakNeumannSolution a b f u →
      ∃ v : Plane → ℝ,
        (v =ᵐ[squareMeasure] u) ∧
        ContDiffOn ℝ 2 v (closure square) ∧
        ∃ C : ℝ≥0, HolderOnWith C α
          (iteratedFDerivWithin ℝ 2 v (closure square)) (closure square) := by
  sorry

end OMA.S_mo_219412
