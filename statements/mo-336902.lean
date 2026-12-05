import Mathlib

/-!
# On the difference of conditional differential entropy of two correlated random variables

Source: https://mathoverflow.net/questions/336902
Credit: @bufoproover

In Update 2, G is uniform on N distinct real values, where N is a positive
integer. Index these values by `Fin N`, from 0 through N − 1, and write `g i`
for the value at index i. The conditional law of S given G = x is Gaussian
with mean x and a common positive variance v = σ². This conditional density
is defined for every real x, although only the N support values enter the
joint law.

At index i, the joint density with respect to counting measure times
Lebesgue measure is the Gaussian density of mean `g i` and variance v,
multiplied by 1/N. The marginal density of S is the sum of these joint
densities over all indices. The conditional law of G given S = s is
represented by its posterior mass function, obtained by dividing the
joint density by the marginal density of S at s.

Both conditional entropies are negative expectations under the joint law
of the natural logarithm of the respective conditional density or mass.
The integrals are finite in this model. The update asks whether the
revised proof establishes the strict inequality h(S | G) − H(G | S) > 0,
where H(G | S) is discrete conditional entropy. The statement records the
inequality proposed in the update.
-/

namespace OMA.S_mo_336902

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def conditionalEntropy {N : ℕ} (g : Fin N → ℝ) (v : NNReal)
    (density : Fin N → ℝ → ℝ) : ℝ :=
  -((∑ i : Fin N, ∫ s : ℝ, Real.log (density i s) ∂(gaussianReal (g i) v)) /
    (N : ℝ))

theorem main :
    ∀ (N : ℕ) (hN : 0 < N) (g : Fin N → ℝ)
      (hg : Function.Injective g) (v : NNReal) (hv : 0 < v),
      let f : ℝ → ℝ → ℝ := fun x => gaussianPDFReal x v
      let joint : Fin N → ℝ → ℝ := fun i s => f (g i) s / (N : ℝ)
      let marginal : ℝ → ℝ := fun s => ∑ i : Fin N, joint i s
      conditionalEntropy g v (fun i => f (g i)) -
        conditionalEntropy g v (fun i s => joint i s / marginal s) > 0 := by
  sorry

end OMA.S_mo_336902
