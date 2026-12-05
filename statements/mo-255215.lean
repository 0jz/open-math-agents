import Mathlib

/-!
# A $q-$binomial identity related to $q-$Narayana polynomials of type B

Source: https://mathoverflow.net/questions/255215
Credit: @bufoproover

The final edit asks for a direct proof by comparing coefficients, after
reporting a proof by reduction to type A. ([mathoverflow.net](https://mathoverflow.net/questions/255215/a-q-binomial-identity-related-to-q-narayana-polynomials-of-type-b))

Let `G(n,k)` be the Gaussian binomial coefficient with parameter `q`. Take
`q` and `t` to be independent indeterminates, with coefficient field
`ℚ(q)(t)`, and let `x` be a polynomial variable over this field. All indices
are natural numbers and all displayed summation limits are inclusive. For
`0 ≤ k ≤ n`, set
$$D_{n,k}(t,q)=\sum_{j=0}^{n-k}q^{j^2+kj}G(n,j)G(n,k+j)t^j.$$
For `0 ≤ k < n`, set
$$c(n,k,t)=\sum_{j=0}^k G(k,j)q^{(n+1-k)j}
  \frac{G(n+j-k-1,j)}{G(n-1,j)}t^j,$$
and for `n > 0` set `c(n,n,t) = 1 + q^n t^n`. Put `R₀ = 1`, and for
`n > 0` set
$$R_n(x,t,q)=\sum_{k=0}^n(-1)^k q^{\binom{k}{2}}
  G(n,k)c(n,k,t)x^{n-k}.$$
This uses the intended exponent `n - k` rather than the printed `n - 2k`,
and the normalization `R₀ = 1` of Cigler’s Corollary 2.1, arXiv:1611.05256.
([arxiv.org](https://arxiv.org/abs/1611.05256v3))

The requested coefficient comparison for
`∑_{k=0}^n D_{n,k}(t,q) R_k(x,t,q) = x^n` is the following: for every
`n ≥ 0` and `0 ≤ m ≤ n`, sum `D_{n,k}` times the coefficient of `x^m` in
`R_k` over `m ≤ k ≤ n`. The result must be one if `m = n` and zero otherwise.
For `k > 0` that coefficient is the summand of `R_k` indexed by `k - m`,
with the power of `x` removed; at `k = m = 0` it is one. Coefficients above
degree `n` vanish on both sides.
-/

namespace OMA.S_mo_255215

open scoped BigOperators

abbrev Coeff := RatFunc (RatFunc ℚ)

noncomputable def q : Coeff :=
  RatFunc.C (RatFunc.X : RatFunc ℚ)

noncomputable def t : Coeff :=
  RatFunc.X

noncomputable def gaussian : ℕ → ℕ → Coeff
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => gaussian n k + q ^ (k + 1) * gaussian n (k + 1)

noncomputable def D (n k : ℕ) : Coeff :=
  ∑ j ∈ Finset.range (n - k + 1),
    q ^ (j ^ 2 + k * j) * gaussian n j * gaussian n (k + j) * t ^ j

noncomputable def c (n k : ℕ) : Coeff :=
  if k < n then
    ∑ j ∈ Finset.range (k + 1),
      gaussian k j * q ^ ((n + 1 - k) * j) *
        gaussian (n + j - k - 1) j / gaussian (n - 1) j * t ^ j
  else
    1 + q ^ n * t ^ n

noncomputable def rCoeff (k m : ℕ) : Coeff :=
  if k = 0 then
    if m = 0 then 1 else 0
  else if m ≤ k then
    (-1 : Coeff) ^ (k - m) * q ^ (Nat.choose (k - m) 2) *
      gaussian k (k - m) * c k (k - m)
  else
    0

theorem main : ∀ n m : ℕ, m ≤ n →
    (∑ k ∈ Finset.Icc m n, D n k * rCoeff k m) =
      (if m = n then 1 else 0) := by
  sorry

end OMA.S_mo_255215
