import Mathlib

/-!
# Non-asymptotic large deviations for a convex set

Source: https://mathoverflow.net/questions/156860
Credit: @bufoproover

The source recalls the large-deviation bound for compact convex sets and for
open convex sets under additional assumptions ensuring a dominating point.
It asks whether there is a Borel convex set Γ in a real Polish topological
vector space E for which the bound
`P((1/n) • ∑ k, X k ∈ Γ) ≤ exp(-n inf_{x ∈ Γ} I(x))`
does not hold for every positive integer n.

The space E carries its Borel σ-algebra. For each sample size n, the n
random variables are measurable and jointly independent on a probability
space with measure P, and each has the same Borel probability law μ on E.
The indices 1 through n are represented by `Fin n`, with index k representing
the original index k + 1. The sample mean uses real scalar multiplication by 1/n.

The rate function I is the Fenchel–Legendre transform of the log moment
generating function: I(x) is the extended-real supremum, over all continuous
real linear functionals f on E, of f(x) minus the logarithm of the integral
of exp(f(y)) against μ. The integral and logarithm allow infinite values.
The infimum over the empty set is +∞, and an infimum of +∞ gives a bound of zero.

An affirmative answer supplies an ambient space, a law, a Borel convex set,
and a sample as above for which the event probability strictly exceeds the
bound at at least one positive sample size.
-/

namespace OMA.S_mo_156860

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def rateFunction {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [MeasurableSpace E] (μ : Measure E) (x : E) : EReal :=
  ⨆ f : E →L[ℝ] ℝ,
    (f x : EReal) - ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp (f y)) ∂μ)

theorem main :
    ∃ (E : Type) (t : TopologicalSpace E) (g : AddCommGroup E),
      letI : TopologicalSpace E := t
      letI : AddCommGroup E := g
      letI : MeasurableSpace E := borel E
      ∃ (m : Module ℝ E),
        letI : Module ℝ E := m
        PolishSpace E ∧ IsTopologicalAddGroup E ∧ ContinuousSMul ℝ E ∧
          ∃ (μ : Measure E) (Γ : Set E),
            IsProbabilityMeasure μ ∧ Convex ℝ Γ ∧ MeasurableSet Γ ∧
              ∃ n : ℕ, 0 < n ∧
                ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
                  letI : MeasurableSpace Ω := mΩ
                  ∃ (P : Measure Ω) (X : Fin n → Ω → E),
                    IsProbabilityMeasure P ∧
                      (∀ k, Measurable (X k) ∧ HasLaw (X k) μ P) ∧
                      iIndepFun X P ∧
                      EReal.exp (-(((n : ℝ) : EReal) * sInf (rateFunction μ '' Γ))) <
                        P {ω | (1 / (n : ℝ)) • (∑ k : Fin n, X k ω) ∈ Γ} := by
  sorry

end OMA.S_mo_156860
