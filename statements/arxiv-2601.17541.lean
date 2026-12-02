import Mathlib

/-!
# One-dimensional and planar random motions with variable propagation speeds

Source: https://arxiv.org/abs/2601.17541
Credit: @bufoproover

We conjecture that, in the hydrodynamic limit, this process is absorbed at a
point in an arbitrarily small time. ([arxiv.org](https://arxiv.org/abs/2601.17541))

The process in question is the one-dimensional motion with direction-dependent
velocity. It starts at a fixed position x₀ in the closed unit interval. Its
velocity at position x is c(1 − x) in the positive direction and −cx in the
negative direction. The initial direction is chosen with probability one half
for each sign, independently of the Poisson clock of rate λ. Each clock jump
reverses the sign. The clock starts at zero, has right-continuous nondecreasing
paths, and its independent increments count jumps in intervals (s, t].
The position is defined by the exponentially weighted integral solving this
velocity equation, with respect to Lebesgue time on [0, t].

The hydrodynamic limit is taken along every sequence of positive speeds and
rates indexed by the natural numbers starting at zero, with c and λ tending
to infinity and λ/c² tending to one. Absorption means convergence in
probability at each fixed real time t > 0 to one and the same point of the
closed unit interval, independent of the scaling sequence. There is no
convergence requirement at time zero and no path-space topology is imposed.
The processes may be realized on any common probability space, with no
independence requirement between different sequence indices.
-/

namespace OMA.S_arxiv_2601_17541

open MeasureTheory ProbabilityTheory Filter Topology

def IsSwitchClock {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (rate : NNReal) (N : NNReal → Ω → ℕ) : Prop :=
  Measurable (fun p : NNReal × Ω => N p.1 p.2) ∧
    (∀ᵐ ω ∂μ, N 0 ω = 0 ∧ Monotone (fun t => N t ω) ∧
      ∀ t, ContinuousWithinAt (fun s => N s ω) (Set.Ici t) t) ∧
    HasIndepIncrements N μ ∧
    ∀ s t, s ≤ t →
      HasLaw (fun ω => N t ω - N s ω) (poissonMeasure (rate * (t - s))) μ

noncomputable def position {Ω : Type*} (x₀ c : ℝ)
    (N : NNReal → Ω → ℕ) (initialSign : Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  1 / 2 + (x₀ - 1 / 2) * Real.exp (-(c * t)) +
    (c / 2) * (∫ u in (0 : ℝ)..t,
      Real.exp (-(c * (t - u))) * (initialSign ω * (-1 : ℝ) ^ (N u.toNNReal ω)))

theorem main :
    ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, ∃ a ∈ Set.Icc (0 : ℝ) 1,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (c : ℕ → ℝ) (rate : ℕ → NNReal)
        (N : ℕ → NNReal → Ω → ℕ) (initialSign : ℕ → Ω → ℝ),
        (∀ n, 0 < c n) →
        (∀ n, 0 < rate n) →
        Tendsto c atTop atTop →
        Tendsto (fun n => (rate n : ℝ)) atTop atTop →
        Tendsto (fun n => (rate n : ℝ) / (c n) ^ 2) atTop (𝓝 1) →
        (∀ n, IsSwitchClock μ (rate n) (N n)) →
        (∀ n, HasLaw (initialSign n)
          ((1 / 2 : ENNReal) • Measure.dirac (1 : ℝ) +
            (1 / 2 : ENNReal) • Measure.dirac (-1 : ℝ)) μ) →
        (∀ n, IndepFun (initialSign n) (fun ω t => N n t ω) μ) →
        ∀ t : ℝ, 0 < t →
          TendstoInMeasure μ (l := atTop)
            (fun n => position x₀ (c n) (N n) (initialSign n) t) (fun _ => a) := by
  sorry

end OMA.S_arxiv_2601_17541
