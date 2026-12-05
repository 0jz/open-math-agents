import Mathlib

/-!
# A 1-D random variable from a random distribution

Source: https://mathoverflow.net/questions/184818
Credit: @bufoproover

Let μ and σ be real and let σμ and σσ be strictly positive. Write N(m, s)
for the normal law with mean m and standard deviation s. Draw m̂ from
N(μ, σμ) and ŝ from N(σ, σσ) independently, then draw X conditionally
from N(m̂, |ŝ|). The conditional draw is realized as m̂ + |ŝ| Z, where Z
is an independent standard normal. In particular, if ŝ = 0 the conditional
law is a point mass at m̂.

Is the proposed density of X correct? It integrates the product of the
N(m̂, |ŝ|) density at x, the N(μ, σμ) density at m̂, and the N(σ, σσ)
density at ŝ, first over ŝ and then over m̂, both over the whole real line
with respect to Lebesgue measure. The integrand is set to zero at ŝ = 0,
a null slice. The claimed normalization constant is 1.

Can the law be put in a known form? The representation is the convolution
of N(μ, σμ) with the law of σσ / 2 times the difference of two independent
one-degree-of-freedom noncentral chi-square variables. Each is the square
of a standard normal shifted by σ / (sqrt(2) σσ).

What are the moments? The statement gives all raw moments, of every
natural-number order n including zero. The binomial sums run from 0
through their respective orders, inclusive. Standard normal moments are
zero in odd orders, one in order zero, and (n - 1) double factorial in
positive even orders.

Can σμ and σσ be estimated from independent and identically distributed
observations of X alone? Neither μ nor σ is supplied, and neither latent
variable is observed. A solution is a single sequence of measurable
estimators, valid for every allowed parameter tuple, whose estimates
from the first n observations (indices 0 through n - 1) converge almost
surely to (σμ, σσ) as n tends to infinity.
-/

namespace OMA.S_mo_184818

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

noncomputable def marginalLaw (μ σ sμ sσ : ℝ) : Measure ℝ :=
  Measure.map (fun p : ℝ × ℝ × ℝ => p.1 + |p.2.1| * p.2.2)
    ((gaussianReal μ (sμ ^ 2).toNNReal).prod
      ((gaussianReal σ (sσ ^ 2).toNNReal).prod (gaussianReal 0 1)))

noncomputable def proposedPDF (μ σ sμ sσ x : ℝ) : ℝ≥0∞ :=
  ∫⁻ m : ℝ, ∫⁻ s : ℝ,
    gaussianPDF m (s ^ 2).toNNReal x *
      gaussianPDF μ (sμ ^ 2).toNNReal m *
      gaussianPDF σ (sσ ^ 2).toNNReal s

noncomputable def noncentralChiSquareOne (shift : ℝ) : Measure ℝ :=
  Measure.map (fun z : ℝ => (z + shift) ^ 2) (gaussianReal 0 1)

noncomputable def standardNormalMomentFormula (n : ℕ) : ℝ :=
  if n % 2 = 0 then (Nat.doubleFactorial (n - 1) : ℝ) else 0

noncomputable def normalMomentFormula (m s : ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sum fun j =>
    (n.choose j : ℝ) * m ^ (n - j) * s ^ j * standardNormalMomentFormula j

theorem main :
    (∀ (μ σ sμ sσ : ℝ), 0 < sμ → 0 < sσ →
      let L := marginalLaw μ σ sμ sσ
      let C := noncentralChiSquareOne (σ / (Real.sqrt 2 * sσ))
      L = (volume : Measure ℝ).withDensity (proposedPDF μ σ sμ sσ) ∧
      L = (gaussianReal μ (sμ ^ 2).toNNReal).conv
        (Measure.map (fun p : ℝ × ℝ => sσ / 2 * (p.1 - p.2)) (C.prod C)) ∧
      (∀ n : ℕ,
        Integrable (fun x : ℝ => x ^ n) L ∧
        moment id n L =
          (Finset.range (n + 1)).sum (fun k =>
            (n.choose k : ℝ) * normalMomentFormula μ sμ (n - k) *
              normalMomentFormula σ sσ k * standardNormalMomentFormula k))) ∧
    (∃ estimate : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ,
      (∀ n : ℕ, Measurable (estimate n)) ∧
      ∀ (μ σ sμ sσ : ℝ), 0 < sμ → 0 < sσ →
        ∀ P : Measure (ℕ → ℝ), IsProbabilityMeasure P →
          iIndepFun (fun (i : ℕ) (xs : ℕ → ℝ) => xs i) P →
          (∀ i : ℕ, Measure.map (fun xs : ℕ → ℝ => xs i) P =
            marginalLaw μ σ sμ sσ) →
          ∀ᵐ xs ∂P,
            Tendsto (fun n : ℕ => estimate n (fun i : Fin n => xs (i : ℕ)))
              atTop (𝓝 (sμ, sσ))) := by
  sorry

end OMA.S_mo_184818
