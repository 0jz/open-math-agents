import Mathlib

/-!
# Simplify multiple sum involving rising factorials

Source: https://mathoverflow.net/questions/415163
Credit: @bufoproover

Let `R(z,h) = z(z+1)⋯(z+h-1)` be the rising factorial and
`F(z,h) = z(z-1)⋯(z-h+1)` the falling factorial, with both empty
products equal to `1`. Put `s = x+y`. The source defines `f(x,y,a,b)`
by summing
`K * R(x,i) * R(y,r) * F(x,l) * F(y,q) /
  (R(s+1,n+m+r+i-k) * F(s-1,q+l+k)) * a^(n+i+l) * b^(m+r+q)`,
where
`K = (-1)^k * (n+m+r+i-k)! * (k+q+l)! /
  (i! * r! * l! * q! * (n+m+r+i+q+l+1))`.
The indices `n,m,i,r,q,l` range over all nonnegative integers, and `k`
ranges from `0` through `n+m`, inclusive.

The source asks to simplify the series in the two independent variables
`a,b`, by carrying out some of the sums. No particular bivariate formula
is prescribed. The first assertion gives an explicit simplification:
for every pair of nonnegative exponents `A,B`, the coefficient of
`a^A b^B` is `T(A,B,0)` plus `T(A-1,B-1,1)` if both exponents are
positive, with no second term otherwise. Here `T(A,B,h)` is the double
sum over `0 ≤ u ≤ A` and `0 ≤ v ≤ B` of
`W(p,j) * F(x-1,u)/u! * F(y-1,v)/v! *
  R(x+1,A-u)/(A-u)! * R(y+1,B-v)/(B-v)!`,
where `p = (A-u)+(B-v)+h`, `j = u+v+h`, and
`W(p,j) = p! * j! / ((p+j+1) * R(s+1,p) * F(s-1,j))`.

The second assertion is the diagonal identity conjectured in the source:
`f(x,y,a,a) = 1/(1-a)^2 - s^2*a/((s-1)*(s+1)*(1-a)^2)`.

Both assertions are coefficientwise formal identities. The coefficients
lie in the fraction field of the polynomial ring over `ℚ` in two
variables, with `x` and `y` the indeterminates indexed by `0` and `1`.
There is no specialization at poles or analytic convergence condition.
The original coefficient of `a^A b^B` uses precisely the terms with
`n+i+l = A` and `m+r+q = B`. After setting `b = a`, the coefficient of
degree `d` is the sum of those coefficients over `A+B = d`, and the
conjectured value is `d+1 - s^2*d/((s-1)*(s+1))`.
-/

namespace OMA.S_mo_415163

open scoped BigOperators

abbrev CoeffField := FractionRing (MvPolynomial (Fin 2) ℚ)

noncomputable def coord (j : Fin 2) : CoeffField :=
  algebraMap (MvPolynomial (Fin 2) ℚ) CoeffField (MvPolynomial.X j)

noncomputable def rise (z : CoeffField) (h : ℕ) : CoeffField :=
  (ascPochhammer CoeffField h).eval z / (h.factorial : CoeffField)

noncomputable def fall (z : CoeffField) (h : ℕ) : CoeffField :=
  (descPochhammer CoeffField h).eval z / (h.factorial : CoeffField)

noncomputable def weight (p j : ℕ) : CoeffField :=
  let s := coord 0 + coord 1
  ((p.factorial * j.factorial : ℕ) : CoeffField) /
    (((p + j + 1 : ℕ) : CoeffField) *
      (ascPochhammer CoeffField p).eval (s + 1) *
      (descPochhammer CoeffField j).eval (s - 1))

noncomputable def summand (n m i r q l k : ℕ) : CoeffField :=
  (-1 : CoeffField) ^ k * weight (n + m + r + i - k) (q + l + k) *
    rise (coord 0) i * rise (coord 1) r *
    fall (coord 0) l * fall (coord 1) q

noncomputable def coeff (A B : ℕ) : CoeffField :=
  ∑ n ∈ Finset.range (A + 1),
    ∑ m ∈ Finset.range (B + 1),
      ∑ i ∈ Finset.range (A + 1),
        ∑ r ∈ Finset.range (B + 1),
          ∑ q ∈ (Finset.range (B + 1)).filter (fun q => m + r + q = B),
            ∑ l ∈ (Finset.range (A + 1)).filter (fun l => n + i + l = A),
              ∑ k ∈ Finset.range (n + m + 1),
                summand n m i r q l k

noncomputable def reducedSum (A B h : ℕ) : CoeffField :=
  ∑ u ∈ Finset.range (A + 1),
    ∑ v ∈ Finset.range (B + 1),
      weight ((A - u) + (B - v) + h) (u + v + h) *
        fall (coord 0 - 1) u * fall (coord 1 - 1) v *
        rise (coord 0 + 1) (A - u) * rise (coord 1 + 1) (B - v)

theorem main :
    (∀ A B : ℕ,
      coeff A B =
        reducedSum A B 0 +
          (if 0 < A ∧ 0 < B then reducedSum (A - 1) (B - 1) 1 else 0)) ∧
    (∀ d : ℕ,
      let s := coord 0 + coord 1
      (∑ A ∈ Finset.range (d + 1), coeff A (d - A)) =
        (d : CoeffField) + 1 - s ^ 2 * (d : CoeffField) / ((s - 1) * (s + 1))) := by
  sorry

end OMA.S_mo_415163
