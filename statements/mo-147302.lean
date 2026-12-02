import Mathlib

/-!
# integrals in Hopf algebras

Source: https://mathoverflow.net/questions/147302
Credit: @bufoproover

Let H be a Hopf algebra over an arbitrary field k, with no assumption of
finite dimensionality. For a group-like element g of the linear dual H*,
define L_g to consist of all x in H such that h * x = g(h) • x for every
h in H, where • denotes scalar multiplication by k.

If H is not semisimple as a ring, when can we find such a g with
g(L_g) ≠ 0? Here a group-like functional is represented by a unital
k-algebra homomorphism from H to k, and g(L_g) ≠ 0 means that there is
some x in L_g with g(x) ≠ 0. The answer stated below is that no such g
exists.
-/

namespace OMA.S_mo_147302

def L {k : Type*} {H : Type*} [Field k] [Ring H] [Algebra k H]
    (g : H →ₐ[k] k) : Set H :=
  {x | ∀ h : H, h * x = g h • x}

theorem main :
    ∀ (k : Type*) (H : Type*) [Field k] [Ring H] [HopfAlgebra k H],
      ¬ IsSemisimpleRing H → ¬ (∃ (g : H →ₐ[k] k) (x : H), x ∈ L g ∧ g x ≠ 0) := by
  sorry

end OMA.S_mo_147302
