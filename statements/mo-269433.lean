import Mathlib

/-!
# Elliptic operator applied to the distance function

Source: https://mathoverflow.net/questions/269433
Credit: @bufoproover

On an open subset Ω of ℝⁿ, for u ∈ C∞(Ω), let Δ_A u = div(A ∇u).
The real matrix field A has smooth entries on all of ℝⁿ and A(x) is
symmetric at every x. The ellipticity constants λ and Λ are positive and
satisfy ⟨v, A(x) w⟩ ≤ Λ ‖v‖ ‖w‖ and λ ‖v‖² ≤ ⟨v, A(x) v⟩ for every
x, v, w ∈ ℝⁿ.

For ρ(x) = dist(x, 0), the question is whether there are real constants K₁
and K₂, depending only on n, λ, and Λ, such that
Δ_A ρ(x) ≤ K₁ / ρ(x) + K₂ at every x ∈ Ω = ℝⁿ ∖ {0}. For each fixed
n, λ, and Λ, the same pair must work for every admissible A. The theorem
states the negative answer suggested by the author's follow-up comment.

The dimension n is a positive natural number. Coordinates and matrix
entries are indexed by Fin n, from 0 through n − 1. The divergence is the
trace of the Fréchet derivative of the vector field y ↦ A(y) ∇u(y),
with both the derivative and the gradient taken within Ω.
-/

namespace OMA.S_mo_269433

open scoped ContDiff

noncomputable def ellipticOp {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
    (fderivWithin ℝ
      (fun y => Matrix.toEuclideanLin (A y) (gradientWithin u Ω y)) Ω x).toLinearMap

theorem main :
    ¬ (∀ (n : ℕ) (lam Lam : ℝ), 0 < n → 0 < lam → 0 < Lam →
      ∃ K₁ K₂ : ℝ,
        ∀ A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ,
          (∀ i j : Fin n, ContDiff ℝ ∞ (fun x => A x i j)) →
          (∀ x, Matrix.IsSymm (A x)) →
          (∀ x v w : EuclideanSpace ℝ (Fin n),
            inner ℝ v (Matrix.toEuclideanLin (A x) w) ≤ Lam * ‖v‖ * ‖w‖) →
          (∀ x v : EuclideanSpace ℝ (Fin n),
            lam * ‖v‖ ^ 2 ≤ inner ℝ v (Matrix.toEuclideanLin (A x) v)) →
          ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
            ellipticOp {y | y ≠ 0} A (fun y => dist y 0) x ≤
              K₁ / dist x 0 + K₂) := by
  sorry

end OMA.S_mo_269433
