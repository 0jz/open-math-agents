import Mathlib

/-!
# Showing the positivity of $p$-adic density of zeroes of a polynomial

Source: https://mathoverflow.net/questions/227342
Credit: @bufoproover

Let $f \in \mathbb{Z}[x_1,\ldots,x_n]$ and let $p$ be a prime. For each
positive integer $t$, let $\nu_t(p)$ be the number of ordered tuples of
units modulo $p^t$ for which $f(\mathbf{x}) \equiv 0 \pmod{p^t}$. Each
tuple of residue classes is counted once.

When the following real limit exists, define
$$
\mu(p) = \lim_{t\to\infty} \frac{p^t \nu_t(p)}{\phi(p^t)^n},
$$
where $\phi$ is Euler's totient function. Show that $\mu(p)>0$ if
$f(\mathbf{x})=0$ has a nonsingular solution all of whose coordinates
are units in $\mathbb{Z}_p$. Nonsingular means that at least one formal
partial derivative evaluates to a nonzero $p$-adic integer; that value
need not be a unit. Existence of the real limit is assumed, not asserted.

The variables are indexed by `Fin n`, with index $i$ corresponding to
$x_{i+1}$. If $n=0$, there is no nonsingular solution. The limit is
indexed by natural numbers $k$ using exponent $t=k+1$.
-/

namespace OMA.S_mo_227342

noncomputable def nu {n : ℕ} (p : ℕ) (f : MvPolynomial (Fin n) ℤ) (t : ℕ) : ℕ :=
  Nat.card {x : Fin n → (ZMod (p ^ t))ˣ //
    MvPolynomial.eval₂ (Int.castRingHom (ZMod (p ^ t))) (fun i => (x i).val) f = 0}

noncomputable def normalizedCount {n : ℕ} (p : ℕ) (f : MvPolynomial (Fin n) ℤ)
    (t : ℕ) : ℝ :=
  (p : ℝ) ^ t * (nu p f t : ℝ) / (Nat.totient (p ^ t) : ℝ) ^ n

theorem main :
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) (f : MvPolynomial (Fin n) ℤ) (μ : ℝ),
      Filter.Tendsto (fun k : ℕ => normalizedCount p f (k + 1)) Filter.atTop (nhds μ) →
      (∃ x : Fin n → (PadicInt p)ˣ,
        MvPolynomial.eval₂ (Int.castRingHom (PadicInt p)) (fun i => (x i).val) f = 0 ∧
        ∃ i : Fin n,
          MvPolynomial.eval₂ (Int.castRingHom (PadicInt p)) (fun j => (x j).val)
            (MvPolynomial.pderiv i f) ≠ 0) →
      0 < μ := by
  sorry

end OMA.S_mo_227342
