import Mathlib

/-!
# Geodesics in Jet Space

Source: https://arxiv.org/abs/2109.13835
Credit: @bufoproover

For every positive integer k, the forward cut time of any geodesic in the
k-jet space of real functions of one real variable is independent of the
starting location along that geodesic.

A jet has coordinates (x, u₀, …, uₖ), with u₀ the function value and uᵢ the
derivative of order i. The horizontal controls a and b give x-velocity a,
uₖ-velocity b, and uᵢ-velocity a times uᵢ₊₁ for 0 ≤ i < k. The two control
directions are orthonormal. The Carnot–Carathéodory distance is the infimum
of the integrals of √(a² + b²) over absolutely continuous horizontal
curves joining the prescribed endpoints, parametrized on [0, 1] with
integrable controls and the horizontal equations holding almost everywhere.

Geodesics are parametrized at unit speed on the whole real line. In the
polynomial description, a single real polynomial F of degree at most k
determines b = F(x) and the time derivative of a is −F(x) times the
derivative of F at x. The zero and constant polynomials are allowed, so
this includes the horizontal lifts of lines, including vertical lines.
Global minimality is not assumed.

At each real starting time s, the forward cut time is the supremum in the
extended reals of the real durations T ≥ 0 for which the distance from
γ(s) to γ(s + T) equals T. The cut time is +∞ if these durations are
unbounded. The conjecture asserts equality of these values for every pair
of real starting times on the same geodesic.
-/

namespace OMA.S_arxiv_2109_13835

open MeasureTheory

abbrev Jet (k : ℕ) := ℝ × EuclideanSpace ℝ (Fin (k + 1))

noncomputable def horizontalVelocity {k : ℕ} (p : Jet k) (a b : ℝ) : Jet k :=
  (a, WithLp.toLp 2 (fun i : Fin (k + 1) =>
    if hi : i.val < k then a * p.2 (Fin.succ (⟨i.val, hi⟩ : Fin k)) else b))

def HasHorizontalControls {k : ℕ} (γ : ℝ → Jet k) (a b : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval γ 0 1 ∧
    IntervalIntegrable a volume 0 1 ∧
    IntervalIntegrable b volume 0 1 ∧
    (∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 1 →
      HasDerivAt γ (horizontalVelocity (γ t) (a t) (b t)) t)

noncomputable def ccDist {k : ℕ} (p q : Jet k) : EReal :=
  sInf {L : EReal | ∃ (γ : ℝ → Jet k) (a b : ℝ → ℝ),
    γ 0 = p ∧ γ 1 = q ∧ HasHorizontalControls γ a b ∧
    L = (↑(∫ t in (0 : ℝ)..1, Real.sqrt (a t ^ 2 + b t ^ 2)) : EReal)}

def IsUnitSpeedGeodesic {k : ℕ} (γ : ℝ → Jet k) : Prop :=
  ∃ (F : Polynomial ℝ) (a : ℝ → ℝ), F.natDegree ≤ k ∧
    ∀ t : ℝ,
      let x := (γ t).1
      let b := F.eval x
      HasDerivAt γ (horizontalVelocity (γ t) (a t) b) t ∧
        HasDerivAt a (-(b * F.derivative.eval x)) t ∧
        a t ^ 2 + b ^ 2 = 1

noncomputable def cutTime {k : ℕ} (γ : ℝ → Jet k) (s : ℝ) : EReal :=
  sSup {d : EReal | ∃ T : ℝ, 0 ≤ T ∧
    ccDist (γ s) (γ (s + T)) = (T : EReal) ∧ d = (T : EReal)}

theorem main :
    ∀ (k : ℕ), 0 < k → ∀ (γ : ℝ → Jet k), IsUnitSpeedGeodesic γ →
      ∀ s r : ℝ, cutTime γ s = cutTime γ r := by
  sorry

end OMA.S_arxiv_2109_13835
