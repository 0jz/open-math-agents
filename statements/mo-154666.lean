import Mathlib

/-!
# Berry-Esseen result for triangular arrays

Source: https://mathoverflow.net/questions/154666
Credit: @bufoproover

Let Xₙᵢ be a triangular array of jointly independent real random variables on
a common probability space. Row n ranges over the positive integers and has n
entries, indexed by `Fin n`, so index 0 in Lean denotes the first entry Xₙ₁.
The entries within each row have the same distribution, which may vary
between rows. Let μₙ be the finite mean of Xₙ₁, σₙ² its finite variance, and
ρₙ its finite third absolute moment about μₙ. The variance is assumed
positive so that the normalization is defined, and σₙ is its positive
square root.

Let Sₙ be the sum of all n entries of row n. Let Fₙ(x) be the probability
that (Sₙ − n μₙ) / (√n σₙ) is at most x, and let Φ be the cumulative
distribution function of the standard normal law. The requested affirmative
answer is that there is a universal constant C > 0 such that
|Fₙ(x) − Φ(x)| ≤ C ρₙ / (σₙ³ √n) for every row n and every real x.
The source also asks, as a fallback, about an O(n⁻ᵃ) rate with
0 < a ≤ 1/2, possibly under additional moment assumptions. The statement
below is the requested inequality, not a claim that its right-hand side
tends to zero.
-/

namespace OMA.S_mo_154666

open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : (n : ℕ+) → Fin n.val → Ω → ℝ),
        let first := fun (n : ℕ+) => X n ⟨0, n.pos⟩
        let μ := fun (n : ℕ+) => ∫ ω, first n ω ∂P
        let centered := fun (n : ℕ+) (ω : Ω) => first n ω - μ n
        let v := fun (n : ℕ+) => variance (first n) P
        let σ := fun (n : ℕ+) => Real.sqrt (v n)
        let ρ := fun (n : ℕ+) => moment (fun ω => |centered n ω|) 3 P
        (∀ n i, Measurable (X n i)) →
        iIndepFun (fun a : (Σ n : ℕ+, Fin n.val) => X a.1 a.2) P →
        (∀ n i, IdentDistrib (X n i) (first n) P P) →
        (∀ n, Integrable (first n) P) →
        (∀ n, Integrable (fun ω => centered n ω ^ (2 : ℕ)) P) →
        (∀ n, Integrable (fun ω => |centered n ω| ^ (3 : ℕ)) P) →
        (∀ n, 0 < v n) →
        ∀ (n : ℕ+) (x : ℝ),
          let S := fun (ω : Ω) => ∑ i : Fin n.val, X n i ω
          let T := fun (ω : Ω) =>
            (S ω - (n.val : ℝ) * μ n) / (Real.sqrt (n.val : ℝ) * σ n)
          |cdf (Measure.map T P) x - cdf (gaussianReal 0 1) x| ≤
            C * ρ n / (σ n ^ (3 : ℕ) * Real.sqrt (n.val : ℝ)) := by
  sorry

end OMA.S_mo_154666
