import Mathlib

/-!
# The Moyal action of a planar vector field

Source: https://mathoverflow.net/questions/169315
Credit: @bufoproover

Let `X = P ∂x + Q ∂y` be any polynomial vector field on the real plane.
Write `A₀ = P` and `A₁ = Q`, with coordinate indices `0` for `x` and `1`
for `y`. On `ℂ[x,y]`, use the real coefficients as complex coefficients.
The operator `D` is either `f ↦ fₓ ⋆ P + fᵧ ⋆ Q` or
`f ↦ P ⋆ fₓ + Q ⋆ fᵧ`. The Boolean is true for coefficients on the left.

1. What is a Leibniz-type formula for `D(f ⋆ g)` for complex polynomials
   `f` and `g`? The formula stated here is `D(f) ⋆ g + f ⋆ D(g)` plus
   the sum over `i = 0, 1` of `(∂ᵢ f) ⋆ [g, Aᵢ]` for coefficients on
   the right, or `[Aᵢ, f] ⋆ (∂ᵢ g)` for coefficients on the left.
   The bracket is `[u, v] = u ⋆ v - v ⋆ u`.
2. Is the number of limit cycles of `X` at most the codimension of the
   range of `D`? Codimension is the algebraic dimension over `ℂ` of the
   quotient by the range, and the inequality compares cardinals.
   The starred sub-question asks whether, for every limit cycle `γ` and
   every smooth real-valued function `f` on the plane, some `p ∈ γ`
   satisfies `D(f)(p) = 0` in `ℂ`. Both yes-or-no assertions are stated
   in the affirmative, for each ordering.

The Moyal product is normalized by `ℏ = 1`, so `t = i/2` is the
coefficient of the first-order Poisson bracket. For `u ⋆ v` with `v`
polynomial, sum over `0 ≤ n ≤ totalDegree v` and `0 ≤ k ≤ n`.
The summand is the ordinary product of `∂x^(n-k) ∂y^k u` and
`∂x^k ∂y^(n-k) v`, multiplied by `t^n (-1)^k binom(n,k) / n!`.
Putting the polynomial on the left instead is computed by replacing
`t` with `-t` in this sum. In the starred sub-question the same finite
formula applies to `∂ᵢ f` and `Aᵢ`, using ordinary real partial
derivatives of the smooth function and embedding their values in `ℂ`.

A periodic orbit is the image of a nonconstant solution on all of `ℝ`
with a positive period, not necessarily its least period. A limit cycle
is a periodic orbit with an open neighborhood containing no other
entire periodic orbit. Each distinct orbit image is counted once,
regardless of parametrization.
-/

namespace OMA.S_mo_169315

open scoped ContDiff

abbrev Plane := Fin 2 → ℝ

abbrev RPoly := MvPolynomial (Fin 2) ℝ

abbrev CPoly := MvPolynomial (Fin 2) ℂ

noncomputable def polynomialField (A : Fin 2 → RPoly) (p : Plane) : Plane :=
  fun i => MvPolynomial.eval p (A i)

def IsPeriodicOrbit (v : Plane → Plane) (γ : Set Plane) : Prop :=
  ∃ (c : ℝ → Plane) (T : ℝ),
    0 < T ∧ Function.Periodic c T ∧ (∃ s t : ℝ, c s ≠ c t) ∧
      IsIntegralCurve c (fun _ => v) ∧ Set.range c = γ

def IsLimitCycle (v : Plane → Plane) (γ : Set Plane) : Prop :=
  IsPeriodicOrbit v γ ∧
    ∃ U : Set Plane, IsOpen U ∧ γ ⊆ U ∧
      ∀ δ : Set Plane, IsPeriodicOrbit v δ → δ ⊆ U → δ = γ

noncomputable def polyPartial (i : Fin 2) : Module.End ℂ CPoly :=
  (MvPolynomial.pderiv (R := ℂ) i).toLinearMap

noncomputable def mixedPartial (a b : ℕ) : Module.End ℂ CPoly :=
  LinearMap.comp (polyPartial 0 ^ a) (polyPartial 1 ^ b)

noncomputable def moyalParameter : ℂ :=
  Complex.I / 2

noncomputable def orderedParameter (coeffOnLeft : Bool) : ℂ :=
  if coeffOnLeft then -moyalParameter else moyalParameter

noncomputable def moyalWeight (t : ℂ) (n k : ℕ) : ℂ :=
  t ^ n * (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) / (Nat.factorial n : ℂ)

noncomputable def moyalRight (t : ℂ) (a : CPoly) : Module.End ℂ CPoly :=
  Finset.sum (Finset.range (a.totalDegree + 1)) fun n =>
    Finset.sum (Finset.range (n + 1)) fun k =>
      moyalWeight t n k •
        LinearMap.comp
          (LinearMap.mul ℂ CPoly (mixedPartial k (n - k) a))
          (mixedPartial (n - k) k)

noncomputable def moyal (f g : CPoly) : CPoly :=
  moyalRight moyalParameter g f

noncomputable def moyalAction (coeffOnLeft : Bool) (a : Fin 2 → CPoly) :
    Module.End ℂ CPoly :=
  Finset.sum Finset.univ fun i : Fin 2 =>
    LinearMap.comp (moyalRight (orderedParameter coeffOnLeft) (a i)) (polyPartial i)

noncomputable def smoothMixed (a b : ℕ) (f : Plane → ℝ) (p : Plane) : ℝ :=
  iteratedFDeriv ℝ (a + b) f p
    (fun j => Pi.single (if j.val < a then (0 : Fin 2) else 1) 1)

noncomputable def smoothMoyalAction (coeffOnLeft : Bool) (a : Fin 2 → CPoly)
    (f : Plane → ℝ) (p : Plane) : ℂ :=
  Finset.sum Finset.univ fun i : Fin 2 =>
    Finset.sum (Finset.range ((a i).totalDegree + 1)) fun n =>
      Finset.sum (Finset.range (n + 1)) fun k =>
        moyalWeight (orderedParameter coeffOnLeft) n k *
          Complex.ofReal
            (smoothMixed (n - k) k (fun q => fderiv ℝ f q (Pi.single i 1)) p) *
          MvPolynomial.eval (fun j => Complex.ofReal (p j))
            (mixedPartial k (n - k) (a i))

theorem main :
    ∀ (A : Fin 2 → RPoly) (coeffOnLeft : Bool),
      let a : Fin 2 → CPoly := fun i => MvPolynomial.map (algebraMap ℝ ℂ) (A i)
      let D := moyalAction coeffOnLeft a
      (∀ f g : CPoly,
        D (moyal f g) =
          moyal (D f) g + moyal f (D g) +
            (Finset.sum Finset.univ fun i : Fin 2 =>
              if coeffOnLeft then
                moyal (moyal (a i) f - moyal f (a i)) (polyPartial i g)
              else
                moyal (polyPartial i f) (moyal g (a i) - moyal (a i) g))) ∧
      (Cardinal.mk {γ : Set Plane // IsLimitCycle (polynomialField A) γ} ≤
        Module.rank ℂ (CPoly ⧸ LinearMap.range D)) ∧
      (∀ (γ : Set Plane) (f : Plane → ℝ),
        IsLimitCycle (polynomialField A) γ → ContDiff ℝ ∞ f →
          ∃ p ∈ γ, smoothMoyalAction coeffOnLeft a f p = 0) := by
  sorry

end OMA.S_mo_169315
