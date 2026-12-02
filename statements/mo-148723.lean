import Mathlib

/-!
# $L^2$ bounds for the gradient of subsolutions to parabolic equation

Source: https://mathoverflow.net/questions/148723
Credit: @bufoproover

Let `n` be a positive integer, `R > 0`, and `C ≥ 0`. Write `B_r` for
the closed Euclidean ball of radius `r` centered at zero. Suppose that
a real-valued classical function `u` satisfies
`|∂ₜu + Δu| ≤ C (|u| + ‖∇u‖)` pointwise on `(ℝⁿ \ B_R) × [0,1]`.
Does it follow that the `L²` norm of `|u| + ‖∇u‖` on
`(B_{3R} \ B_{2R}) × [0,1/2]` is at most a constant times the `L∞` norm
of `u` on `(B_{4R} \ B_R) × [0,1]`? The affirmative statement takes
the estimate constant to be positive and to depend only on `n`, `R`,
and the differential inequality coefficient `C`.

Spatial coordinates are indexed by `Fin n`. The gradient and Laplacian
are spatial, with the Laplacian given by the sum of the pure second
spatial derivatives. Classical regularity means that `u`, its first time
derivative, and its first and second spatial derivatives are continuous
on the cylinder. The time derivative is taken within `[0,1]`, so it is
one-sided at the endpoints. Both norms are with respect to restricted
product Lebesgue measure, with `L∞` interpreted as the essential
supremum and infinite norm values allowed.
-/

namespace OMA.S_mo_148723

open MeasureTheory

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev SpaceTime (n : ℕ) := Space n × ℝ

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (R C : ℝ), 0 < R → 0 ≤ C →
      ∃ K : ℝ, 0 < K ∧
        ∀ u : SpaceTime n → ℝ,
          let B := Metric.closedBall (0 : Space n)
          let Ω := Set.univ \ B R
          let I := Set.Icc (0 : ℝ) 1
          let Q := Set.prod Ω I
          let ut := fun p : SpaceTime n => derivWithin (fun t => u (p.1, t)) I p.2
          let gu := fun p : SpaceTime n => gradient (fun x => u (x, p.2)) p.1
          let Δu := fun p : SpaceTime n =>
            Laplacian.laplacian (fun x => u (x, p.2)) p.1
          let hess := fun p : SpaceTime n =>
            iteratedFDeriv ℝ 2 (fun x => u (x, p.2)) p.1
          let f := fun p : SpaceTime n => ‖u p‖ + ‖gu p‖
          let μ := (volume : Measure (Space n)).prod (volume : Measure ℝ)
          ContinuousOn u Q →
          (∀ x ∈ Ω, DifferentiableOn ℝ (fun t => u (x, t)) I) →
          (∀ t ∈ I, ContDiffOn ℝ 2 (fun x => u (x, t)) Ω) →
          ContinuousOn ut Q →
          ContinuousOn gu Q →
          ContinuousOn hess Q →
          (∀ p ∈ Q, ‖ut p + Δu p‖ ≤ C * f p) →
          eLpNorm f 2
              (μ.restrict (Set.prod (B (3 * R) \ B (2 * R)) (Set.Icc 0 (1 / 2)))) ≤
            ENNReal.ofReal K * eLpNorm u ⊤
              (μ.restrict (Set.prod (B (4 * R) \ B R) I)) := by
  sorry

end OMA.S_mo_148723
