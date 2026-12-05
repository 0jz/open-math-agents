import Mathlib

/-!
# Stability of convergence in distribution under randomization

Source: https://mathoverflow.net/questions/178664
Credit: @bufoproover

On one probability space, let B be a standard Brownian motion and fix a
deterministic T > 0. Let m and M be the infimum and supremum, respectively,
of B on the closed time interval [0,T].

For each positive integer n, let Xⁿ be a real-valued stochastic process
indexed by t ∈ ℝ, with nonnegative continuous paths almost surely. Assume
that its whole-line time integral is finite and equals its integral over
the same random interval [m,M] almost surely. Let Y be a real-valued process
indexed by t ∈ ℝ, with a continuous distribution function at each fixed t.
Assume that its whole-line time integral is also finite and equals its
integral over [m,M] almost surely. The lower limit of the whole-line
integral for Y is read as −∞.

Fixed-time evaluations of Xⁿ and Y are measurable. No joint measurability
or path continuity is assumed for Y. Time integrals are pathwise Lebesgue
integrals, and a finite whole-line integral means Lebesgue integrability,
including for signed Y. Convergence in distribution means weak convergence
of the laws of the almost surely measurable integral random variables.

If for every real x > 0 the integrals of Xⁿ over [−x,x] converge in
distribution as n tends to infinity to the integral of Y over [−x,x],
does the same convergence hold for the whole-line integrals? The statement
gives the affirmative answer, including the edit in which Xⁿ is the same
nonnegative continuous process X for every n.
-/

namespace OMA.S_mo_178664

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ)
      (X : ℕ+ → ℝ → Ω → ℝ) (Y : ℝ → Ω → ℝ),
    0 < T →
    IsBrownianReal B P →
    let m : Ω → ℝ := fun ω => sInf ((fun s => B s ω) '' Set.Icc 0 T)
    let M : Ω → ℝ := fun ω => sSup ((fun s => B s ω) '' Set.Icc 0 T)
    (∀ n t, Measurable (X n t)) →
    (∀ t, Measurable (Y t)) →
    (∀ n, ∀ᵐ ω ∂P, Continuous (fun t => X n t ω)) →
    (∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ X n t ω) →
    (∀ n, ∀ᵐ ω ∂P,
      Integrable (fun t => X n t ω) volume ∧
        (∫ t, X n t ω) = (∫ t in Set.Icc (m ω) (M ω), X n t ω)) →
    (∀ t : ℝ, Continuous (fun x : ℝ => cdf (Measure.map (Y t) P) x)) →
    (∀ᵐ ω ∂P,
      Integrable (fun t => Y t ω) volume ∧
        (∫ t, Y t ω) = (∫ t in Set.Icc (m ω) (M ω), Y t ω)) →
    (∀ x : ℝ, 0 < x →
      TendstoInDistribution
        (fun (n : ℕ+) (ω : Ω) => ∫ t in Set.Icc (-x) x, X n t ω) atTop
        (fun ω => ∫ t in Set.Icc (-x) x, Y t ω) (fun _ => P) P) →
    TendstoInDistribution
      (fun (n : ℕ+) (ω : Ω) => ∫ t, X n t ω) atTop
      (fun ω => ∫ t, Y t ω) (fun _ => P) P := by
  sorry

end OMA.S_mo_178664
