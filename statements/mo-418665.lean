import Mathlib
/-! # Rational point of a curve over function fields
https://mathoverflow.net/questions/418665

Counterexample in the smooth plane quartic model: by the plane genus formula
such a curve has genus (4-1)(4-2)/2 = 3. Smoothness is tested over the
algebraic closure by the homogeneous Jacobian criterion. -/
namespace OMA.S_mo_418665
abbrev K := RatFunc ℂ
open MvPolynomial
 theorem main : ∃ F : MvPolynomial (Fin 3) K, F.IsHomogeneous 4 ∧ F ≠ 0 ∧
 (∀ p : Fin 3 → AlgebraicClosure K, p ≠ 0 → aeval p F = 0 →
   ∃ i, aeval p (pderiv i F) ≠ 0) ∧
 (∀ p : Fin 3 → K, eval p F = 0 → p = 0) := by sorry
end OMA.S_mo_418665
