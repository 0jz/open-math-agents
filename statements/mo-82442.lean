import Mathlib

/-!
# Whitney approximation without second countable

Source: https://mathoverflow.net/questions/82442
Credit: @bufoproover

Whitney approximation says that if `N` is a smooth Hausdorff manifold that
is second-countable or paracompact, then for every continuous map
`F : N → ℝ^k` and every continuous positive tolerance `ε : N → ℝ`, there is
a smooth map `G : N → ℝ^k` whose error at each point `x` is bounded by `ε x`.
The source asks whether there are analogues under weaker hypotheses or
whether there is a counterexample.

The precise subquestion stated here is whether there is a counterexample
when neither second countability nor paracompactness is assumed. The theorem
asserts that the unrestricted approximation property fails: some smooth
Hausdorff manifold, continuous map, and continuous positive tolerance admit
no smooth approximation with the prescribed bound.

Manifolds are finite-dimensional and without boundary. The dimensions `n`
and `k` range over all natural numbers, including zero, and the Euclidean
coordinates are indexed by `Fin n` and `Fin k`. The tolerance is strictly
positive at every point. An approximant must be globally defined and `C^∞`,
with `‖G x - F x‖ ≤ ε x` in the Euclidean norm for every `x : N`.
-/

namespace OMA.S_mo_82442

open scoped Manifold ContDiff

theorem main :
    ¬ (∀ (n k : ℕ) (N : Type*) [TopologicalSpace N] [T2Space N]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
      (F : N → EuclideanSpace ℝ (Fin k)) (ε : N → ℝ),
      Continuous F → Continuous ε → (∀ x : N, 0 < ε x) →
        ∃ G : N → EuclideanSpace ℝ (Fin k),
          ContMDiff (𝓡 n) (𝓡 k) ∞ G ∧
            ∀ x : N, ‖G x - F x‖ ≤ ε x) := by
  sorry

end OMA.S_mo_82442
