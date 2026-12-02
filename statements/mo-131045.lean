import Mathlib

/-!
# Centers of maximal subgroups in p-groups

Source: https://mathoverflow.net/questions/131045
Credit: @bufoproover

What can be said about a finite p-group G for which every maximal subgroup has
the same center as G? Cossey and Hawkes (Sets of p-powers as conjugacy class sizes,
Proc. Amer. Math. Soc. 128 (2000), 49–51) proved that every finite set of powers
of p containing 1 is the set of conjugacy class sizes of some class-two p-group.
The source notes that this gives a class-two example with the center property
and asks in particular whether such a group can have nilpotency class greater
than two.

The statement answers this existence question affirmatively: the witness is
a finite p-group for some prime p. Maximal means maximal among proper subgroups.
The center of each such subgroup M is compared with the center of G via the
inclusion of M into G. The lower central series starts at G at index zero, so
class greater than two means that the term at index two is nontrivial.
-/

namespace OMA.S_mo_131045

theorem main :
    ∃ p : ℕ, Nat.Prime p ∧
      ∃ (G : Type) (g : Group G),
        letI : Group G := g
        Finite G ∧ IsPGroup p G ∧
          (⊤ : Subgroup G).lowerCentralSeries 2 ≠ ⊥ ∧
          ∀ M : Subgroup G, IsCoatom M →
            (Subgroup.center (↥M)).map M.subtype = Subgroup.center G := by
  sorry

end OMA.S_mo_131045
