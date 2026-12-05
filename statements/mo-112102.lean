import Mathlib

/-!
# Computing a density function for the integral of a stochastic process, given its transition function

Source: https://mathoverflow.net/questions/112102
Credit: @bufoproover

Let P be a real-valued Markov process on [0, t_f], where t_f > 0, with
P(0) = x₀ almost surely. For every pair of times 0 ≤ t_a < t_b ≤ t_f,
the transition probability from x_a at time t_a has Lebesgue density
f(x_b | x_a, t_a, t_b) in the arrival state x_b. Is it possible to find
a density for the law of I = ∫₀^{t_f} P(s) ds in terms of f and x₀?

The process is jointly measurable on the time interval and its paths
are Lebesgue integrable there almost surely. Values outside the time
interval are immaterial. The transition densities specify versions of
probability kernels. The Markov property is expressed by the
finite-dimensional factorization: for every n ≥ 0 and every list
0 = t₀ < t₁ < ⋯ < tₙ ≤ t_f, the probability of the prescribed Borel
sets at the positive observation times is obtained by iterating the
successive kernels starting from x₀. The times are indexed by
Fin (n + 1), and the set indexed by i in Fin n is prescribed at time
t_{i+1}. With no positive observation times the probability is one.

The affirmative answer asks, for each realizable choice of t_f, x₀,
and f, for one law that equals the pushforward law of I for every
realization of those data and is absolutely continuous with respect
to Lebesgue measure.
-/

namespace OMA.S_mo_112102

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def rectangleMass (κ : ℝ → ℝ → Kernel ℝ ℝ) :
    (n : ℕ) → (Fin (n + 1) → ℝ) → (Fin n → Set ℝ) → ℝ → ℝ≥0∞
  | 0, _, _, _ => 1
  | n + 1, t, A, x =>
      ∫⁻ y in A 0,
        rectangleMass κ n (fun i => t i.succ) (fun i => A i.succ) y
          ∂(κ (t 0) (t 1) x)

def Realizes {Ω : Type*} [MeasurableSpace Ω] (tf x₀ : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ≥0∞) (μ : Measure Ω) (P : ℝ → Ω → ℝ) : Prop :=
  Measurable (fun z : ↥(Set.Icc (0 : ℝ) tf) × Ω => P z.1.val z.2) ∧
    (∀ᵐ ω ∂μ, P 0 ω = x₀) ∧
    (∀ᵐ ω ∂μ, IntervalIntegrable (fun s => P s ω) volume 0 tf) ∧
    ∃ κ : ℝ → ℝ → Kernel ℝ ℝ,
      (∀ (ta tb : ℝ), 0 ≤ ta → ta < tb → tb ≤ tf →
        IsMarkovKernel (κ ta tb) ∧
          ∀ xa : ℝ, Measurable (fun xb => f xb xa ta tb) ∧
            κ ta tb xa = (volume : Measure ℝ).withDensity (fun xb => f xb xa ta tb)) ∧
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ),
        t 0 = 0 → StrictMono t → (∀ i, t i ≤ tf) →
          ∀ (A : Fin n → Set ℝ), (∀ i, MeasurableSet (A i)) →
            μ {ω | ∀ i : Fin n, P (t i.succ) ω ∈ A i} = rectangleMass κ n t A x₀

theorem main :
    ∀ (tf x₀ : ℝ), 0 < tf →
      ∀ (f : ℝ → ℝ → ℝ → ℝ → ℝ≥0∞),
        ∃ ν : Measure ℝ,
          ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
            (P : ℝ → Ω → ℝ),
            Realizes tf x₀ f μ P →
              ν.AbsolutelyContinuous volume ∧
                Measure.map (fun ω => ∫ s in (0 : ℝ)..tf, P s ω) μ = ν := by
  sorry

end OMA.S_mo_112102
