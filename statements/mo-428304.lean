import Mathlib
/-! # Evaluation of a summation involving Hermite polynomials
https://mathoverflow.net/questions/428304

Evaluate (3), the source's Mehler-kernel representation of the sum, using only polynomial arithmetic in the order recursion.
-/
namespace OMA.S_mo_428304
open Polynomial
noncomputable def K (x y u : ℝ) := Real.exp (-(1/2 : ℝ)*Real.log (1-u^2) + 2*u*x*y/(1+u) - u^2*(x-y)^2/(1-u^2))
noncomputable def A : ℝ[X] := (1-X^2)^2
noncomputable def B (x y : ℝ) : ℝ[X] := X*(1-X^2)+C (2*x*y)*(1+X^2)-X*C (2*(x^2+y^2))
noncomputable def P (x y : ℝ) : ℕ → ℝ[X]
| 0 => 1
| n+1 => A * derivative (P x y n) + (B x y - C (n:ℝ) * derivative A) * P x y n
theorem main : ∀ (x y : ℝ) (s : ℕ) (u : ℝ), |u| < 1 → u^s * iteratedDeriv s (K x y) u = u^s * K x y u * (P x y s).eval u / (A.eval u)^s := by sorry
end OMA.S_mo_428304
