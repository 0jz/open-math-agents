import Mathlib

/-!
# Largest subsets of quadrics consisting of nonorthogonal vectors

Source: https://mathoverflow.net/questions/124337
Credit: @bufoproover

Let A be a finite commutative ring, M a finite A-module, and q : M → A
a quadratic form. Thus q (a • m) = a² q m for all a and m, and the polar
form B_q (x, y) = q (x + y) - q x - q y is bilinear. Let Q be the set
of vectors m with q m = 0.

For fixed q, find a subset S of Q of largest cardinality such that
B_q (x, y) is nonzero for every pair of distinct vectors x and y in S.
Known upper and lower bounds are also welcome. More generally, allow
the choice of q itself: with A and M fixed, find a form and a subset
that attain the largest cardinality over all forms on M.

Subsets are represented by finsets of vectors, not projective points.
The zero vector is not excluded from Q. The pairing is the polar form
itself, without dividing by two. Largest means that every admissible
competitor has cardinality at most that of S.
-/

namespace OMA.S_mo_124337

variable {A : Type*} {M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

def Admissible (q : QuadraticForm A M) (S : Finset M) : Prop :=
  (∀ m ∈ S, q m = 0) ∧
    (S : Set M).Pairwise (fun x y => QuadraticMap.polar (q : M → A) x y ≠ 0)

theorem main :
    ∀ [Finite A] [Finite M],
      (∀ q : QuadraticForm A M, ∃ S : Finset M,
        Admissible q S ∧
          ∀ T : Finset M, Admissible q T → T.card ≤ S.card) ∧
      (∃ (q : QuadraticForm A M) (S : Finset M),
        Admissible q S ∧
          ∀ (r : QuadraticForm A M) (T : Finset M),
            Admissible r T → T.card ≤ S.card) := by
  sorry

end OMA.S_mo_124337
