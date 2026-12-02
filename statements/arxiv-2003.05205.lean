import Mathlib

/-!
# Totally $T$-adic functions of small height

Source: https://arxiv.org/abs/2003.05205
Credit: @bufoproover

For each fixed prime power $q=p^n$, with $p$ prime and $n\ge 1$, are there
infinitely many totally $T$-adic functions over $\mathbb F_q(T)$ of height
exactly $1/(q+1)$, the minimum positive height?

The functions are elements of a fixed algebraic closure of $\mathbb F_q(T)$.
An element is totally $T$-adic if its minimal polynomial over $\mathbb F_q(T)$
splits completely in the completion at $T=0$, the Laurent series field
$\mathbb F_q((T))$. The polynomial over the completion is formed by taking
the Laurent series expansion at $T=0$ of each coefficient.

To compute the height, clear denominators in the minimal polynomial and remove
the common factor of its coefficients to obtain a primitive polynomial
$F(T,X)$ in $\mathbb F_q[T][X]$. The height is $\deg_T F/\deg_X F$.
Here $\deg_T F$ is the maximum of the $T$-degrees of the nonzero coefficients
of $X^i$, indexed by nonnegative integers $i$, and $\deg_X F$ is the degree
in the outer variable. Multiplication by a nonzero constant in $\mathbb F_q$
does not change either degree. The affirmative statement counts distinct
elements of the algebraic closure, not classes of conjugate elements.
-/

namespace OMA.S_arxiv_2003_05205

open RatFunc LaurentSeries

def IsTotallyTAdic {k : Type*} [Field k]
    (a : AlgebraicClosure (RatFunc k)) : Prop :=
  ((minpoly (RatFunc k) a).sum
    (fun i c => Polynomial.monomial i (↑c : LaurentSeries k))).Splits

def HasHeight {k : Type*} [Field k]
    (a : AlgebraicClosure (RatFunc k)) (h : ℝ) : Prop :=
  ∃ (F : Polynomial (Polynomial k)) (c : RatFunc k),
    F.IsPrimitive ∧
    c ≠ 0 ∧
    F.map (algebraMap (Polynomial k) (RatFunc k)) =
      Polynomial.C c * minpoly (RatFunc k) a ∧
    ((F.support.sup (fun i => (F.coeff i).natDegree) : ℕ) : ℝ) /
      (F.natDegree : ℝ) = h

theorem main : ∀ (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ), 0 < n →
    let k := GaloisField p n
    Set.Infinite {a : AlgebraicClosure (RatFunc k) |
      IsTotallyTAdic a ∧ HasHeight a (1 / (((p ^ n : ℕ) : ℝ) + 1))} := by
  sorry

end OMA.S_arxiv_2003_05205
