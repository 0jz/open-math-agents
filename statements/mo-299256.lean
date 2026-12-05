import Mathlib

/-!
# Density of squares of radial eigenfunctions

Source: https://mathoverflow.net/questions/299256
Credit: @bufoproover

On the unit disc, the separated Laplace eigenfunctions in polar coordinates
have the form `Rₙₖ(r) exp(ikθ)`, with `k ∈ ℤ`, `n ∈ ℕ`, and
`Rₙₖ(r) = Jₖ(λₙₖ r)`, where `Jₖ` is the Bessel function of the first kind.
The source asks whether the uniqueness property for the radial eigenfunctions
persists after squaring them: for any fixed `k`, if a continuous real function
`g` on `[0, 1]` satisfies `∫₀¹ Rₙₖ(r)² g(r) dr = 0` for every radial mode
`n`, must `g` vanish identically, including at both endpoints?

The question is posed for Neumann boundary conditions at `r = 1`; Dirichlet
answers are invited as an alternative. The source expects an affirmative
answer for `k = 0` and gives no prediction for other orders. The statement
formalizes the affirmative Neumann implication for an arbitrary fixed `k`.

Instead of enumerating the radial modes by natural numbers, we test all
positive parameters `t` at which `Jₖ` has derivative zero. For `k = 0` we
also test the constant mode `R(r) = 1`, which corresponds to parameter zero.
The Bessel function is obtained from Mathlib at nonnegative integer order,
or from its power series on versions without that definition, using
`J₋ₘ(x) = (-1)ᵐ Jₘ(x)` for negative orders. The integral is with respect to
ordinary Lebesgue measure `dr`, with no radial weight. The extension of `g`
by its endpoint values is used only to write the interval integrals.
-/

namespace OMA.S_mo_299256

open MeasureTheory

noncomputable def besselJ (k : ℤ) (x : ℝ) : ℝ :=
  let n := k.natAbs
  let j : ℝ := by
    first
    | exact (Complex.besselJ (n : ℂ) (x : ℂ)).re
    | exact tsum (fun m : ℕ =>
        (-1 : ℝ) ^ m * (x / 2) ^ (2 * m + n) /
          ((Nat.factorial m : ℝ) * (Nat.factorial (m + n) : ℝ)))
  (if k < 0 then (-1 : ℝ) ^ n else 1) * j

theorem main :
    ∀ (k : ℤ) (g : ContinuousMap (Set.Icc (0 : ℝ) 1) ℝ),
      (∀ t : ℝ, 0 < t → HasDerivAt (besselJ k) 0 t →
        (∫ r in (0 : ℝ)..1,
          (besselJ k (t * r)) ^ 2 * Set.IccExtend zero_le_one (fun x => g x) r) = 0) →
      (k = 0 → (∫ r in (0 : ℝ)..1, Set.IccExtend zero_le_one (fun x => g x) r) = 0) →
      g = 0 := by
  sorry

end OMA.S_mo_299256
