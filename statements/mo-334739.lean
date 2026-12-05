import Mathlib

/-!
# Limits of the wave equation with piecewise constant propagation speed

Source: https://mathoverflow.net/questions/334739
Credit: @bufoproover

The wave equation ∂²u/∂t² = c(x)² ∂²u/∂x² becomes −ω²u = c(x)²u″
at real frequency ω. Let c be a real-valued speed on ℝ, taken to be
nowhere zero as required by the constant-speed wave factors. For every
real mesh width Δ > 0, set cΔ(x) = c(iΔ) on the half-open cell
[iΔ, (i + 1)Δ), where i ranges over all integers. Assume the stated
approximation property: cΔ(x) tends to c(x) at every x as Δ tends to
zero through positive real values.

At the same frequency, compare solutions uΔ for cΔ with a solution u
for c, using the same complex values of u and u′ at an arbitrary
common point x₀. A solution is a state (u,v) obtained from these data
by integrating the locally Lebesgue-integrable right-hand side
(v, −(ω/c)²u), so v = u′ and the second-order equation holds almost
everywhere. For cΔ this matches uΔ and uΔ′ across the cell interfaces.

Must uΔ(x) tend to u(x) at every x as Δ tends to zero from above?
The conjectured answer is no in general. Only the wave amplitude,
not its derivative, is compared in this pointwise limit.
-/

namespace OMA.S_mo_334739

open Filter MeasureTheory

noncomputable def sampledSpeed (c : ℝ → ℝ) (Δ x : ℝ) : ℝ :=
  c ((Int.floor (x / Δ) : ℝ) * Δ)

def IsSolution (c : ℝ → ℝ) (ω x₀ : ℝ) (z₀ : ℂ × ℂ)
    (z : ℝ → ℂ × ℂ) : Prop :=
  let rhs : ℝ → ℂ × ℂ := fun x =>
    ((z x).2, -((Complex.ofReal ω / Complex.ofReal (c x)) ^ 2) * (z x).1)
  LocallyIntegrable rhs volume ∧
    ∀ x : ℝ, z x = z₀ + (∫ t in x₀..x, rhs t)

theorem main :
    ¬ (∀ (c : ℝ → ℝ) (ω x₀ : ℝ) (z₀ : ℂ × ℂ)
        (z : ℝ → ℂ × ℂ) (zΔ : ℝ → ℝ → ℂ × ℂ),
      (∀ x : ℝ, c x ≠ 0) →
      (∀ x : ℝ, Tendsto (fun Δ : ℝ => sampledSpeed c Δ x)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (c x))) →
      IsSolution c ω x₀ z₀ z →
      (∀ Δ : ℝ, 0 < Δ → IsSolution (sampledSpeed c Δ) ω x₀ z₀ (zΔ Δ)) →
      ∀ x : ℝ, Tendsto (fun Δ : ℝ => (zΔ Δ x).1)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (z x).1)) := by
  sorry

end OMA.S_mo_334739
