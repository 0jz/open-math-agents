import Mathlib

/-!
# Equalizer in Free groups

Source: https://mathoverflow.net/questions/194247
Credit: @bufoproover

For each positive integer `N`, let `F_N` be the free group on
`x_1, …, x_N`. For `1 ≤ i ≤ N`, define `d_i : F_N → F_{N-1}` by
sending `x_r` to `x_r` if `r < i`, to `1` if `r = i`, and to
`x_{r-1}` if `i < r`. Let `E_N` be the subgroup of elements on which
all the `d_i` agree. What is a minimal generating set of `E_N`?
The source withdraws its proposed list of permuted products of generators
and iterated commutators, since it need not be contained in `E_N`.

Here `N = n + 1`, and an index `i : Fin (n + 1)` labels `x_(i.val + 1)`.
Order words in the signed generators first by length and then
lexicographically by generator index, with the inverse letter before
the positive letter at each index. Let `r(w)` be the group element
represented by the least word in the right coset `E_N w`. The least
word is reduced, and a word representing `v` belongs to this coset
exactly when `w * v⁻¹ ∈ E_N`.

The specified generating set consists of the nonidentity elements
`t * x_i * r(t * x_i)⁻¹`, where `t` runs over the chosen representatives
and `i` runs from `1` to `N`. Minimal means that the set generates `E_N`
and no proper subset does. This includes `N = 1`, when the agreement
condition imposes no restriction and the construction gives `{x_1}`.
-/

namespace OMA.S_mo_194247

def delete {n : ℕ} (i : Fin (n + 1)) :
    FreeGroup (Fin (n + 1)) →* FreeGroup (Fin n) :=
  FreeGroup.lift
    (show Fin (n + 1) → FreeGroup (Fin n) from
      Fin.insertNth i (1 : FreeGroup (Fin n)) FreeGroup.of)

noncomputable def equalizer (n : ℕ) : Subgroup (FreeGroup (Fin (n + 1))) :=
  ⨅ i : Fin (n + 1), ⨅ j : Fin (n + 1), MonoidHom.eqLocus (delete i) (delete j)

def IsShortlexRep {n : ℕ} (w : FreeGroup (Fin (n + 1)))
    (t : List (Fin (n + 1) × Bool)) : Prop :=
  w * (FreeGroup.mk t)⁻¹ ∈ equalizer n ∧
    ∀ v : List (Fin (n + 1) × Bool), w * (FreeGroup.mk v)⁻¹ ∈ equalizer n →
      ¬ List.Shortlex
        (Prod.Lex (fun a b : Fin (n + 1) => a < b) (fun a b : Bool => a < b)) v t

def schreierSet (n : ℕ) : Set (FreeGroup (Fin (n + 1))) :=
  {g | g ≠ 1 ∧
    ∃ (t u : List (Fin (n + 1) × Bool)) (i : Fin (n + 1)),
      IsShortlexRep (FreeGroup.mk t) t ∧
      IsShortlexRep (FreeGroup.mk t * FreeGroup.of i) u ∧
      g = FreeGroup.mk t * FreeGroup.of i * (FreeGroup.mk u)⁻¹}

theorem main : ∀ n : ℕ,
    Minimal (fun S : Set (FreeGroup (Fin (n + 1))) => Subgroup.closure S = equalizer n)
      (schreierSet n) := by
  sorry

end OMA.S_mo_194247
