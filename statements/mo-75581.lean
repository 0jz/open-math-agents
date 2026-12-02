import Mathlib

/-!
MathOverflow #75581: If `f` is an irreducible holomorphic germ in `𝒪_{ℂⁿ,0}`, is the germ
induced by `f` at every point `z` sufficiently close to the origin (with `f z = 0`) irreducible
in `𝒪_{ℂⁿ,z}`? (Huybrechts, Complex Geometry, Prop. 1.1.35.)

In the local ring `𝒪_{ℂⁿ,z}` of germs of holomorphic functions at `z`, the units are exactly the
germs not vanishing at `z`. So the germ of a holomorphic `f` at `z` is irreducible iff `f z = 0`
(non-unit) and `f` is not, near `z`, a product `g * h` of two holomorphic germs vanishing at `z`.
-/

open Filter Topology

namespace OMA.S_mo_75581

/-- The germ of `f` at `z` is an irreducible element of `𝒪_{ℂⁿ,z}`. -/
def IrredGerm {n : ℕ} (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : Prop :=
  f z = 0 ∧ ¬ ∃ g h : (Fin n → ℂ) → ℂ, AnalyticAt ℂ g z ∧ AnalyticAt ℂ h z ∧
    g z = 0 ∧ h z = 0 ∧ f =ᶠ[𝓝 z] g * h

theorem main : ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ), AnalyticAt ℂ f 0 → IrredGerm f 0 →
    ∀ᶠ z in 𝓝 0, f z = 0 → IrredGerm f z := by
  sorry

end OMA.S_mo_75581
