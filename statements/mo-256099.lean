import Mathlib

/-!
# Is Determinant a Hochschild coboundary?

Source: https://mathoverflow.net/questions/256099
Credit: @bufoproover

For n > 2, is there an associative unital complex algebra structure on
ℂ^n for which the determinant n-form D is a Hochschild coboundary? If
so, what is an explicit (n − 1)-linear scalar map β with δβ = D?

If associativity is dropped, the source gives the dimension-two
multiplication (a, b) × (c, d) = (ad, bc), which satisfies xy = τ(yx)
for the involutive automorphism τ(a, b) = (b, a). Can D be obtained as
a coboundary in every dimension in this nonassociative setting?

Coordinates and argument slots are indexed from zero, and the arguments
of D are the rows of the matrix. Multiplication is complex bilinear on
the usual vector space. The first question requires a two-sided unit.
The second does not require a unit, associativity, or an involution. It
ranges over n ≥ 2, since in dimension one D has Hochschild degree zero
and there is no incoming differential.

The coefficients are in the dual bimodule A*. A degree-r cochain f is
represented by (x₀, …, xᵣ) ↦ f(x₁, …, xᵣ)(x₀). On n arguments, δβ
contracts slots i and i + 1 by multiplication with sign (−1)^i for
0 ≤ i ≤ n − 2, then adds β(xₙ₋₁ × x₀, x₁, …, xₙ₋₂) with sign
(−1)^(n − 1). Without associativity, coboundary means membership in the
image of this formula, not exactness in a cochain complex.

The two answers are stated independently. In the associative unital
case there is no such β. In the nonassociative case, an explicit witness
uses the first coordinate f(x) = x₀ and the first coordinate vector u:
take x × y = f(x)y − f(y)x and β(y₁, …, yₙ₋₁) = D(u, y₁, …, yₙ₋₁)/2.
The equation δβ = D is required on every tuple.
-/

namespace OMA.S_mo_256099

open scoped BigOperators

abbrev Vec (n : ℕ) := Fin n → ℂ

abbrev BilinearMultiplication (n : ℕ) := Vec n →ₗ[ℂ] Vec n →ₗ[ℂ] Vec n

abbrev ScalarForm (n m : ℕ) := MultilinearMap ℂ (fun _ : Fin m => Vec n) ℂ

noncomputable def hochschildCoboundary {n k : ℕ}
    (μ : BilinearMultiplication n) (β : ScalarForm n (k + 1))
    (x : Fin (k + 2) → Vec n) : ℂ :=
  (∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val *
    β (Function.update (fun j : Fin (k + 1) => x (i.succ.succAbove j)) i
      (μ (x i.castSucc) (x i.succ)))) +
  (-1 : ℂ) ^ (k + 1) *
    β (Function.update (fun j : Fin (k + 1) => x j.castSucc) 0
      (μ (x (Fin.last (k + 1))) (x 0)))

def SolvesCoboundaryEquation {k : ℕ} (μ : BilinearMultiplication (k + 2))
    (β : ScalarForm (k + 2) (k + 1)) : Prop :=
  ∀ x : Fin (k + 2) → Vec (k + 2),
    hochschildCoboundary μ β x = Matrix.det (Matrix.of x)

def HasAssociativeUnitalSolution (k : ℕ) : Prop :=
  ∃ (μ : BilinearMultiplication (k + 2)) (e : Vec (k + 2))
    (β : ScalarForm (k + 2) (k + 1)),
    (∀ a b c, μ (μ a b) c = μ a (μ b c)) ∧
    (∀ a, μ e a = a ∧ μ a e = a) ∧
    SolvesCoboundaryEquation μ β

noncomputable def explicitMultiplication (k : ℕ) :
    BilinearMultiplication (k + 2) :=
  let b : BilinearMultiplication (k + 2) :=
    (LinearMap.lsmul ℂ (Vec (k + 2))).comp
      (LinearMap.proj (0 : Fin (k + 2)) : Vec (k + 2) →ₗ[ℂ] ℂ)
  b - b.flip

noncomputable def explicitBeta (k : ℕ) : ScalarForm (k + 2) (k + 1) :=
  (2 : ℂ)⁻¹ •
    ((Matrix.detRowAlternating (n := Fin (k + 2)) (R := ℂ)).toMultilinearMap.curryLeft
      (fun i => if i = 0 then 1 else 0))

def AssociativeAnswer : Prop :=
  ∀ k : ℕ, 2 < k + 2 → ¬ HasAssociativeUnitalSolution k

def NonassociativeAnswer : Prop :=
  ∀ k : ℕ, SolvesCoboundaryEquation (explicitMultiplication k) (explicitBeta k)

theorem main : AssociativeAnswer ∧ NonassociativeAnswer := by
  sorry

end OMA.S_mo_256099
