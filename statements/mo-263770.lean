import Mathlib

/-!
# Change of generators and shortest product in groups

Source: https://mathoverflow.net/questions/263770
Credit: @bufoproover

Chao Xu asked the MathOverflow question. For a generating set B of a group G,
let ℓ_B(x) be the minimum length of a list of elements of B and their inverses
whose ordered product is x. Entries may repeat. The empty list has length zero
and product equal to the identity. A set generates G if its subgroup closure
is the whole group.

For a finite set X, let ℓ_B(X) be the sum of ℓ_B(x) over x in X, counting each
element once and taking the empty sum to be zero. Only finite totals are
inputs to the bound: an infinite X has no finite total, since every
nonidentity element has positive word length.

The question asks for a bound on ℓ_{B'}(b) in terms of ℓ_B(B'), uniform over
generating sets B' and elements b of the fixed set B. The example in the
source is the additive group ℤ with B = {1} and the bound
ℓ_{B'}(1) ≤ ℓ_B(B').

The statement below addresses the explicitly requested rank-two free-group
sub-question. Take G to be the free group on Fin 2, with a and b indexed by
0 and 1 respectively, and let B = {a, b}. For every finite generating set B',
bound the length of each of a and b in B' in terms of the total length of B'
in B. The source does not prescribe a formula or require an optimal bound;
the explicit answer stated here is f(n) = 2 · 3^n − 1.
-/

namespace OMA.S_mo_263770

noncomputable def wordLength {G : Type*} [Group G] (B : Set G) (x : G) : ℕ :=
  sInf {n : ℕ | ∃ w : List G,
    w.length = n ∧ w.prod = x ∧ (∀ g ∈ w, g ∈ B ∨ g⁻¹ ∈ B)}

def standardBasis : Set (FreeGroup (Fin 2)) :=
  Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))

theorem main :
    ∀ B' : Finset (FreeGroup (Fin 2)),
      Subgroup.closure (B' : Set (FreeGroup (Fin 2))) = ⊤ →
        ∀ b ∈ standardBasis,
          wordLength (B' : Set (FreeGroup (Fin 2))) b ≤
            2 * 3 ^ (Finset.sum B' (wordLength standardBasis)) - 1 := by
  sorry

end OMA.S_mo_263770
