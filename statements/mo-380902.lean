import Mathlib
/-! # Closed geodesics and eigenvalues in a non-regular graph
https://mathoverflow.net/questions/380902
-/
namespace OMA.S_mo_380902
open Matrix
noncomputable def hashimoto {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun e f => if G.Adj e.1 e.2 ∧ e.2 = f.1 ∧ G.Adj f.1 f.2 ∧ e.1 ≠ f.2 then 1 else 0

theorem main : ∀ (n D : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 2 ≤ D →
    (∀ v, G.degree v ≤ D) → ∀ γ : ℝ, 0 ≤ γ →
    (∀ᶠ k : ℕ in Filter.atTop, ((hashimoto G) ^ (2*k)).trace ≤ γ ^ (2*k)) →
    ∀ (eig : ℝ) (x : Fin n → ℝ), x ≠ 0 → (G.adjMatrix ℝ).mulVec x = eig • x →
    let r := max γ (Real.sqrt (D-1 : ℝ))
    |eig| ≤ r + (D-1 : ℝ)/r := by sorry
end OMA.S_mo_380902
