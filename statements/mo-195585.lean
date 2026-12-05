import Mathlib

/-!
# A difficult integral which the Risch algorithm shows is not elementary

Source: https://mathoverflow.net/questions/195585
Credit: @bufoproover

For real `δ` with `0 < δ < 1`, find an expression in terms of `a` and `δ`
for the integral from `δ` to `1` of
`(a^x - 1) * (a^(1 - x) - 1) / (x * (1 - x))`. The question suggests
using exponential integrals and asks how to handle negative real arguments
or compute the integral another way.

We take `a` to be a positive real base, including `a = 1`, and use real
powers. The integral is with respect to Lebesgue measure. The singularity
at `x = 1` is removable, so Lean's value of zero for the quotient at that
endpoint does not affect the integral.

The exact evaluation is `G(δ) - G(1 - δ) - G(1)`, where `t = log a` and
`G(s) = H(t * s) + a * H(-(t * s))`. Here `H(z)` is the sum of
`z^k / (k * k!)` over integers `k ≥ 1`, indexed in Lean by `n : ℕ` with
`k = n + 1`. The series converges for every real `z`, so the formula
requires no branch choice for negative arguments.
-/

namespace OMA.S_mo_195585

noncomputable def H (z : ℝ) : ℝ :=
  tsum (fun n : ℕ =>
    z ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (Nat.factorial (n + 1) : ℝ)))

theorem main :
    ∀ (a δ : ℝ), 0 < a → 0 < δ → δ < 1 →
      let t := Real.log a
      let G : ℝ → ℝ := fun s => H (t * s) + a * H (-(t * s))
      intervalIntegral
        (fun x : ℝ => ((Real.rpow a x - 1) * (Real.rpow a (1 - x) - 1)) /
          (x * (1 - x)))
        δ 1 MeasureTheory.volume =
        G δ - G (1 - δ) - G 1 := by
  sorry

end OMA.S_mo_195585
