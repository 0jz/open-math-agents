import Mathlib
/-! # Limit circle/point of an ODE with finite eigenvalues
https://mathoverflow.net/questions/320161 -/
namespace OMA.S_mo_320161
open Set MeasureTheory
/-- In the outward coordinate t=|x| on the half-line x=d*t. -/
def Sol (a d E : ℝ) (y : ℝ → ℝ) := ∀ t > 0, DifferentiableAt ℝ y t ∧
  HasDerivAt (fun u => u^2 * deriv y u) (((d*t/2+a)^2+a-E)*y t) t
/-- Weyl's non-limit-circle test: a real spectral parameter with a solution not locally L² at the endpoint. -/
def LP (a d : ℝ) (near : ℝ → Set ℝ) := ∃ E y, Sol a d E y ∧ ∀ c > 0, ¬ IntegrableOn (fun t => (y t)^2) (near c)
theorem main : ∀ a : ℝ, 0 < a → ∀ d : ℝ, (d = 1 ∨ d = -1) →
  LP a d (Ioo 0) ∧ LP a d Ioi := by sorry
end OMA.S_mo_320161
