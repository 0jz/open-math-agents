import Mathlib

/-!
# Values attained by the coheight of $(H \setminus H^\times)^k$ as a function of $H$ and $k$

Source: https://mathoverflow.net/questions/267977
Credit: @bufoproover

Let $H$ be a multiplicatively written monoid and let $M = H \setminus H^\times$
be its set of nonunits. An ideal is a subset that absorbs multiplication by
arbitrary elements of $H$ on both sides. A prime ideal is a proper ideal whose
complement is closed under multiplication. The empty ideal is allowed.

For each positive integer $k$, put $M^k = \{x_1 \cdots x_k : x_1,\ldots,x_k \in M\}$,
using products of exactly $k$ factors in the indicated order. Let $\mu_k(H)$ be
the supremum of the positive integers $n$ for which there are prime ideals
$\mathfrak p_1,\ldots,\mathfrak p_n$ with $\mathfrak p_{i-1}\subsetneq\mathfrak p_i$
for every $1\le i\le n$, where $\mathfrak p_0=M^k$ need not itself be a prime
ideal or an ideal. The supremum is taken in the extended nonnegative integers:
the empty supremum is $0$, and an unbounded supremum is $\infty$.

Let $V(H)=\{\mu_k(H): k\ge 1\}$, including the value at $k=1$.

- Q1. For every commutative monoid $H$, is $V(H)$ bounded by a finite integer,
  and is it an interval? The boundedness question allows $0$ as a value in
  accordance with the empty-supremum convention. An interval contains every
  value between any two of its members.
- Q2. Does there exist a commutative monoid $H$ with at least one nonunit such
  that $\mu_k(H)\ne 1$ for some integer $k\ge 2$?
- Q3. Is $\mu_k(H)\le 1$ for every monoid $H$, not necessarily commutative, and
  every positive integer $k$?

The statement gives the affirmative answers to these questions.
-/

namespace OMA.S_mo_267977

open scoped Pointwise

def IsPrimeMonoidIdeal {H : Type*} [Monoid H] (P : Set H) : Prop :=
  P ≠ Set.univ ∧
    (∀ a b : H, b ∈ P → a * b ∈ P ∧ b * a ∈ P) ∧
    (∀ a b : H, a ∉ P → b ∉ P → a * b ∉ P)

noncomputable def coheight (H : Type*) [Monoid H] (k : ℕ+) : ℕ∞ :=
  sSup {m : ℕ∞ | ∃ n : ℕ+, m = ((n : ℕ) : ℕ∞) ∧
    ∃ p : Fin ((n : ℕ) + 1) → Set H,
      p 0 = nonunits H ^ (k : ℕ) ∧
        ∀ i : Fin (n : ℕ),
          IsPrimeMonoidIdeal (p i.succ) ∧ p i.castSucc < p i.succ}

def values (H : Type*) [Monoid H] : Set ℕ∞ :=
  Set.range (coheight H)

theorem main :
    (∀ (H : Type*) [CommMonoid H],
      (∃ b : ℕ, values H ⊆ Set.Iic (b : ℕ∞)) ∧ Set.OrdConnected (values H)) ∧
    (∃ (H : Type) (h : CommMonoid H),
      letI : CommMonoid H := h
      (nonunits H).Nonempty ∧ ∃ k : ℕ+, 2 ≤ (k : ℕ) ∧ coheight H k ≠ 1) ∧
    (∀ (H : Type*) [Monoid H] (k : ℕ+), coheight H k ≤ 1) := by
  sorry

end OMA.S_mo_267977
