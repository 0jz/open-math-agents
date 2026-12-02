import Mathlib

/-!
# Potentially identity elements in an Abelian group

Source: https://mathoverflow.net/questions/155179
Credit: @bufoproover

Let A be an abelian group that admits an associative unital ring structure.
An element x of A is potentially identity if some associative unital ring R
has an additive isomorphism to A carrying its multiplicative identity to x.
Determine the set of all such elements.

Multiplication need not be commutative, and the zero ring is allowed. The
witness ring can be taken in the same universe as A by transport of structure.

The set is given in terms of the canonical ring of additive endomorphisms of A,
with multiplication given by composition. For each subring S containing the
identity endomorphism, take the elements x such that every a in A is f(x) for
some f in S, and remove the kernels of all nonzero f in S. Take the union of
these sets over all such S.
-/

namespace OMA.S_mo_155179

open Set

def potentialIdentities.{u} (A : Type u) [AddCommGroup A] : Set A :=
  {x | ∃ (R : Type u) (r : Ring R),
    letI : Ring R := r
    ∃ e : R ≃+ A, e 1 = x}

variable (A : Type*) [AddCommGroup A]

theorem main :
    (potentialIdentities A).Nonempty →
    potentialIdentities A =
      (⋃ S : Subring (AddMonoid.End A),
        (⋂ a : A, ⋃ f : S, {x : A | (f : AddMonoid.End A) x = a}) \
          (⋃ f : S, {x : A | (f : AddMonoid.End A) ≠ 0 ∧
            (f : AddMonoid.End A) x = 0})) := by
  sorry

end OMA.S_mo_155179
