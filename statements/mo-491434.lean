import Mathlib

/-!
# MO 491434: a basis of the integral lattice in weight 24, level 1

Source: https://mathoverflow.net/questions/491434
Credit: @mjkang-estrella

The question. Consider the `ℤ`-lattice of modular forms `f = ∑ aₙ qⁿ` of weight `24` and level
`1` whose coefficients `aₙ` are integers for all `n ≥ 1` (the constant term `a₀` is not
constrained). Give a basis of this lattice whose elements are written in terms of Ramanujan's
`Q = E₄` and `R = E₆`.

Answer formalized here. With `D = (Q³ - R²)/1728` (the discriminant), the three forms
* `B0 = D²`,
* `B1 = (309 D² + D R² + R⁴/2016) / 65`,
* `B2 = R⁴ / 2016`
are modular forms of weight `24` and level `1`, and they form a `ℤ`-basis of the lattice: a
weight `24` level `1` form has integral coefficients `aₙ` for all `n ≥ 1` if and only if it is an
integral linear combination of `B0, B1, B2`, and such a combination is unique.

Already answered on MathOverflow: this basis is the one in the answer that solves the linear
system for the coefficients of `q¹, …, q⁵`; that answer checked integrality only up to `q⁵`
(and left the remaining coefficients as probably easy), which `main` now covers for all `n`.
The other answer there proposes a different basis, but its second element has non-integral
coefficients (`-1/6` at `q¹`).

Encoding choices.
* Modular forms of weight `24` and level `1` are Mathlib's `ModularForm 𝒮ℒ 24`; `Q` and `R` are
  Mathlib's normalized Eisenstein series `E₄` and `E₆` (constant term `1`), as functions on the
  upper half plane `ℍ`.
* The coefficient `aₙ` of `f` is `(qExpansion 1 f).coeff n`, Mathlib's `q`-expansion with
  `q = exp(2πiz)`; integrality means it equals the image of some integer.
* The basis elements are given as functions on `ℍ` (polynomials in `Q` and `R`); part one of `main`
  says each is a weight `24` level `1` modular form, part two that the lattice is exactly the set
  of their integral combinations, and part three that they are linearly independent over `ℤ`.
-/

namespace OMA.S_mo_491434

open UpperHalfPlane ModularForm MatrixGroups

/-- `Q = E₄`. -/
noncomputable def Q (z : ℍ) : ℂ := E₄ z

/-- `R = E₆`. -/
noncomputable def R (z : ℍ) : ℂ := E₆ z

/-- `D = (Q³ - R²)/1728`. -/
noncomputable def D (z : ℍ) : ℂ := (Q z ^ 3 - R z ^ 2) / 1728

/-- `B0 = D²`. -/
noncomputable def B0 (z : ℍ) : ℂ := D z ^ 2

/-- `B1 = (309 D² + D R² + R⁴/2016)/65`. -/
noncomputable def B1 (z : ℍ) : ℂ := (309 * D z ^ 2 + D z * R z ^ 2 + R z ^ 4 / 2016) / 65

/-- `B2 = R⁴/2016`. -/
noncomputable def B2 (z : ℍ) : ℂ := R z ^ 4 / 2016

/-- The coefficients `aₙ`, `n ≥ 1`, of the `q`-expansion of `f` are integers. -/
def IntegralCoeffs (f : ModularForm 𝒮ℒ 24) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, (qExpansion 1 f).coeff n = m

/-- `B0, B1, B2` are weight `24` level `1` modular forms forming a `ℤ`-basis of the lattice of
such forms with integral coefficients `aₙ` for `n ≥ 1`. -/
theorem main :
    (∃ g0 g1 g2 : ModularForm 𝒮ℒ 24, ⇑g0 = B0 ∧ ⇑g1 = B1 ∧ ⇑g2 = B2) ∧
    (∀ f : ModularForm 𝒮ℒ 24, IntegralCoeffs f ↔
      ∃ a b c : ℤ, ⇑f = (a : ℂ) • B0 + (b : ℂ) • B1 + (c : ℂ) • B2) ∧
    (∀ a b c : ℤ, (a : ℂ) • B0 + (b : ℂ) • B1 + (c : ℂ) • B2 = 0 → a = 0 ∧ b = 0 ∧ c = 0) := by
  sorry

end OMA.S_mo_491434
