import Mathlib

/-!
# Is being a full ring of quotients a Morita invariant property?

Source: https://mathoverflow.net/questions/124856
Credit: @bufoproover

An associative unital ring, not necessarily commutative, is classical if every
regular element is a unit. An element is regular when multiplication by it on
the left and on the right are both injective, and a unit has a two-sided
multiplicative inverse. In this sense, a classical ring is its own classical
ring of fractions, also called a full quotient ring.

The main question asks whether classicality is Morita invariant: for any
Morita equivalent rings R and S, is R classical if and only if S is classical?
Morita equivalence is expressed by the existence of a ℤ-linear equivalence
of the categories of unital left modules, using the canonical ℤ-algebra
structure on each ring. The statement gives the affirmative answer.
-/

namespace OMA.S_mo_124856

def IsClassicalRing (R : Type*) [Ring R] : Prop :=
  ∀ a : R, IsRegular a → IsUnit a

theorem main :
    ∀ (R : Type*) (S : Type*) [Ring R] [Ring S],
      Nonempty (MoritaEquivalence ℤ R S) → (IsClassicalRing R ↔ IsClassicalRing S) := by
  sorry

end OMA.S_mo_124856
