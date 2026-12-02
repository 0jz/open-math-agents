import Mathlib
/-! # How a circle acts on the Cayley plane with exactly three fixed points
https://mathoverflow.net/questions/458260

Complex coordinates on the octonions: the imaginary vector part is a complex triple.
Use the rank-one Hermitian matrix model, with adjacent entries x,y, opposite entry z,
and diagonal a,b,c. Vanishing principal minors and x*y=b*z are the rank-one equations
(on b>0 this is the middle affine chart; on b=0 the remainder is a Hermitian 2 by 2 block).
-/
namespace OMA.S_mo_458260
open ComplexConjugate
abbrev O := ℂ × (Fin 3 → ℂ)
noncomputable def n (x : O) := Complex.normSq x.1 + ∑ i, Complex.normSq (x.2 i)
noncomputable def prodO (x y : O) : O :=
  (x.1*y.1 - ∑ i, x.2 i * conj (y.2 i), fun i => x.1*y.2 i + conj y.1*x.2 i + conj (x.2 (i+1)*y.2 (i+2) - x.2 (i+2)*y.2 (i+1)))
abbrev D := (Fin 3 → ℝ) × (Fin 3 → O)
def valid (p : D) : Prop := let d := p.1; let v := p.2
  d 0 + d 1 + d 2 = 1 ∧ (∀ i, 0 ≤ d i) ∧ n (v 0) = d 0*d 1 ∧ n (v 1) = d 1*d 2 ∧ n (v 2) = d 0*d 2 ∧ prodO (v 0) (v 1) = (d 1 : ℂ) • v 2
abbrev Plane := {p : D // valid p}
theorem main : ∃ f : Circle → Plane → Plane, Continuous (Function.uncurry f) ∧ (∀ x, f 1 x = x) ∧ (∀ s t x, f (s*t) x = f s (f t x)) ∧ Nonempty ({x : Plane // ∀ t, f t x = x} ≃ Fin 3) := by sorry
end OMA.S_mo_458260
