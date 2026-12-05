import Mathlib

/-!
# Wave equation with 'spring' integral boundary condition

Source: https://mathoverflow.net/questions/313840
Credit: @bufoproover

Given a real forcing function U and real constants m, ω, and V₀ with
m ≠ 0, find real fields u and P on [0,1] × [0,∞) satisfying
u_t + P_x = x U(t) and P_t + u_x = 0, with u(x,0) = P(x,0) = 0
for every x in [0,1]. For every t ≥ 0 require u(1,t) = 0 and
couple the left endpoint to a real spring displacement V by
P(0,t) / m = V_tt(t) + ω² V(t) and u(0,t) = V_t(t), with V(0) = V₀.
The question is whether the system is solvable in general; an analytical
solution is preferred, but no particular formula is conjectured.

The source does not prescribe a solution class. Here U is Lebesgue
integrable on each bounded interval [0,T], the fields are continuous
on the closed strip, and V is C² on [0,∞), with right derivatives at
zero. The field equations are imposed in the integrated characteristic
sense: the change in u + P along a segment of speed 1, or in u − P
along a segment of speed −1, is the time integral of x U(t) along
that segment. This is required for every such segment in the strip,
including segments meeting the initial or spatial boundary. No
compatibility conditions on U(0) or ω² V₀ are imposed, and the field
derivatives need not extend continuously from the initial corners.

The original coupled boundary equations are the conditions on a
solution. Neither of the derived boundary formulas in the post is
imposed separately; the posted integral rewrite omits ω² V₀ from
its left-hand side.
-/

namespace OMA.S_mo_313840

open MeasureTheory intervalIntegral

def timeDomain : Set ℝ := Set.Ici 0

def strip : Set (ℝ × ℝ) := Set.prod (Set.Icc 0 1) timeDomain

def SatisfiesTransport (c : ℝ) (U : ℝ → ℝ) (w : ℝ × ℝ → ℝ) : Prop :=
  ∀ (x s t : ℝ), s ≤ t → (x, s) ∈ strip →
    (x + c * (t - s), t) ∈ strip →
      w (x + c * (t - s), t) - w (x, s) =
        (∫ τ in s..t, (x + c * (τ - s)) * U τ)

theorem main :
    ∀ (U : ℝ → ℝ) (m ω V₀ : ℝ),
      m ≠ 0 →
      (∀ T ∈ timeDomain, IntervalIntegrable U volume 0 T) →
      ∃ (u P : ℝ × ℝ → ℝ) (V : ℝ → ℝ),
        ContinuousOn u strip ∧
        ContinuousOn P strip ∧
        ContDiffOn ℝ 2 V timeDomain ∧
        SatisfiesTransport 1 U (fun z => u z + P z) ∧
        SatisfiesTransport (-1) U (fun z => u z - P z) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, u (x, 0) = 0 ∧ P (x, 0) = 0) ∧
        (∀ t ∈ timeDomain,
          u (1, t) = 0 ∧
          P (0, t) / m = iteratedDerivWithin 2 V timeDomain t + ω ^ 2 * V t ∧
          u (0, t) = derivWithin V timeDomain t) ∧
        V 0 = V₀ := by
  sorry

end OMA.S_mo_313840
