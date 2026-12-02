import Mathlib

/-! Tame ramification and separability of the reduction
https://mathoverflow.net/questions/368239 -/
namespace OMA.S_mo_368239
open Polynomial

/-- First three Taylor coefficients of any member of the cubic fiber pencil cannot
all vanish. The reciprocal chart interchanges the two generators. -/
def noTriple (K : Type) [Field K] : Prop := ∀ a b x : K, a ≠ 0 ∨ b ≠ 0 →
 a*(x^3+6*x)+b*(1+6*x^2)=0 → a*(3*x^2+6)+b*(12*x)=0 → a*(3*x)+6*b ≠ 0

theorem main :
 let P : ℤ_[3][X] := X^3+6*X
 let Q : ℤ_[3][X] := 1+6*X^2
 let p := P.map (PadicInt.toZMod (p := 3))
 let q := Q.map (PadicInt.toZMod (p := 3))
 (∀ x y : AlgebraicClosure ℚ_[3], x^3+6*x*y^2=0 → y^3+6*x^2*y=0 → x=0 ∧ y=0) ∧
 noTriple (AlgebraicClosure ℚ_[3]) ∧
 (∀ x y : AlgebraicClosure (ZMod 3), x^3+6*x*y^2=0 → y^3+6*x^2*y=0 → x=0 ∧ y=0) ∧
 p = X^3 ∧ q = 1 ∧ p.natDegree = 3 ∧ p.derivative*q-p*q.derivative=0 := by sorry
end OMA.S_mo_368239
