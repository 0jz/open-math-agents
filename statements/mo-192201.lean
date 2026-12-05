import Mathlib

/-!
# Are these identities Newton series?

Source: https://mathoverflow.net/questions/192201
Credit: @bufoproover

Can the displayed zeta and digamma identities be interpreted as taking a
Newton transform, dividing the coefficient of index `n` by `n + 1`, and
applying the inverse Newton transform at `-1`? What operation on the original
function does this coefficient division represent, and is there a table of
such rules analogous to a Fourier-transform table? The Fourier differintegral
motivates the question; no Fourier identity is asserted.

The Newton coefficients are `Δ^n f(0)` at the nodes `0, 1, ...`, with
`Δ f(x) = f(x + 1) - f(x)`. The reconstruction basis is the falling product
`x (x - 1) ... (x - n + 1)` divided by `n!`, with empty product `1`.
The outer sums are limits of initial partial sums in increasing index order,
starting at `n = 0`, so conditional convergence is allowed. The inner sums
run from `k = 0` through `k = n`, inclusive. At `-1`, the basis value
`binom(-1,n) = (-1)^n` combines with the forward-difference sign
`(-1)^(k-n)` to give `(-1)^k`.

The displayed special-function identities are premises, not evaluations to
be proved. For complex `s ≠ 1`, the zeta input at node `k` is
`1 / (k + 1)^(s - 1)`, using the principal complex power of the positive
base, and the prefactor `1 / (s - 1)` multiplies the resulting sum. For
positive real `z`, the digamma input at node `k` is `ln(z + k)`, represented
by the principal complex logarithm on these positive arguments. The value
`ψ(z)` is the logarithmic derivative of the real Gamma function, embedded
in `ℂ`.

The operation table gives rules for addition, multiplication by the
argument, forward difference, normalized forward antidifference, and
coefficient division. The normalized Newton antidifference `F` has constant
coefficient zero and coefficient `Δ^n f(0)` at index `n + 1`. At `x ≠ -1`,
division and reconstruction give the quotient `F(x + 1)/(x + 1)` with
the convergence condition of the corresponding antidifference series.
At `x = -1`, convergence of the divided series gives its value as the right
derivative of `F` at zero along the real axis. For this derivative rule the
antidifference series is required to represent `F` only on some interval
`[0,r)` with `r > 0`. Reconstruction values at divergent arguments are
not used.
-/

namespace OMA.S_mo_192201

open scoped BigOperators

def HasOrderedSum (a : ℕ → ℂ) (v : ℂ) : Prop :=
  Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, a n)
    Filter.atTop (nhds v)

noncomputable def newtonCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  Nat.iterate (fwdDiff (1 : ℂ)) n f 0

def HasNewtonSum (a : ℕ → ℂ) (x v : ℂ) : Prop :=
  HasOrderedSum (fun n => Ring.choose x n * a n) v

noncomputable def newtonInverse (a : ℕ → ℂ) (x : ℂ) : ℂ := by
  classical
  exact if h : ∃ v, HasNewtonSum a x v then Classical.choose h else 0

noncomputable def antidifferenceCoeffs (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => a n

noncomputable def dividedCoeffs (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a n / ((n : ℂ) + 1)

noncomputable def alternatingTerm (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (1 / ((n : ℂ) + 1)) *
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * (-1 : ℂ) ^ k * f (k : ℂ)

def NewtonOperationTable : Prop :=
  (∀ (f g : ℂ → ℂ) (n : ℕ),
    newtonCoeff (fun x => f x + g x) n = newtonCoeff f n + newtonCoeff g n) ∧
  (∀ (f : ℂ → ℂ) (n : ℕ),
    newtonCoeff (fun x => x * f x) n =
      (n : ℂ) * (newtonCoeff f n + newtonCoeff f (n - 1))) ∧
  (∀ (f : ℂ → ℂ) (n : ℕ),
    newtonCoeff (fwdDiff (1 : ℂ) f) n = newtonCoeff f (n + 1)) ∧
  (∀ f : ℂ → ℂ,
    let a := newtonCoeff f
    let b := antidifferenceCoeffs a
    let F := newtonInverse b
    F 0 = 0 ∧
    (∀ m : ℕ, HasNewtonSum a (m : ℂ) (f (m : ℂ)) ∧
      fwdDiff (1 : ℂ) F (m : ℂ) = f (m : ℂ)) ∧
    (∀ x u w : ℂ, HasNewtonSum b x u → HasNewtonSum b (x + 1) w →
      HasNewtonSum a x (w - u)) ∧
    (∀ x v : ℂ, x ≠ -1 →
      (HasNewtonSum (dividedCoeffs a) x v ↔
        HasNewtonSum b (x + 1) ((x + 1) * v))) ∧
    (∀ n : ℕ, Ring.choose (-1 : ℂ) n * dividedCoeffs a n = alternatingTerm f n) ∧
    (∀ v : ℂ, HasNewtonSum (dividedCoeffs a) (-1) v →
      ∃ r : ℝ, 0 < r ∧
        (∀ y ∈ Set.Ico (0 : ℝ) r, HasNewtonSum b (y : ℂ) (F (y : ℂ))) ∧
        HasDerivWithinAt (fun y : ℝ => F (y : ℂ)) v (Set.Ico (0 : ℝ) r) 0))

theorem main :
    NewtonOperationTable ∧
    (∀ s : ℂ, s ≠ 1 →
      let f : ℂ → ℂ := fun x => 1 / Complex.cpow (x + 1) (s - 1)
      ∀ v : ℂ, HasOrderedSum (alternatingTerm f) v →
        riemannZeta s = (1 / (s - 1)) * v →
        HasNewtonSum (dividedCoeffs (newtonCoeff f)) (-1) v) ∧
    (∀ z : ℝ, 0 < z →
      let f : ℂ → ℂ := fun x => Complex.log ((z : ℂ) + x)
      let v : ℂ := Complex.ofReal (logDeriv Real.Gamma z)
      HasOrderedSum (alternatingTerm f) v →
        HasNewtonSum (dividedCoeffs (newtonCoeff f)) (-1) v) := by
  sorry

end OMA.S_mo_192201
