import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# MathOverflow 459677: Can the Weyl algebra be free over its invariant subalgebra?

Posed by jg1896 (December 3, 2023; https://mathoverflow.net/questions/459677): given the `n`-th
Weyl algebra `A_n(k)` over an algebraically closed field `k` of characteristic zero and a finite
subgroup `G ≤ Aut_k(A_n(k))`, can `A_n(k)` be a finitely generated free module over `A_n(k)^G` for
some nontrivial finite group `G`?
-/

namespace OMA.S_mo_459677

/-- Generating commutation relations of the `n`-th Weyl algebra
`A_n(k) = k⟨x_1, ..., x_n, ∂_1, ..., ∂_n⟩ / ([x_i, x_j], [∂_i, ∂_j], [∂_i, x_j] - δ_{ij})`. -/
inductive WeylRel (k : Type*) [CommRing k] (n : ℕ) :
    FreeAlgebra k (Fin n ⊕ Fin n) → FreeAlgebra k (Fin n ⊕ Fin n) → Prop
  | comm_x (i j : Fin n) :
      WeylRel k n (FreeAlgebra.ι k (Sum.inl i) * FreeAlgebra.ι k (Sum.inl j))
        (FreeAlgebra.ι k (Sum.inl j) * FreeAlgebra.ι k (Sum.inl i))
  | comm_d (i j : Fin n) :
      WeylRel k n (FreeAlgebra.ι k (Sum.inr i) * FreeAlgebra.ι k (Sum.inr j))
        (FreeAlgebra.ι k (Sum.inr j) * FreeAlgebra.ι k (Sum.inr i))
  | comm_dx (i j : Fin n) :
      WeylRel k n (FreeAlgebra.ι k (Sum.inr i) * FreeAlgebra.ι k (Sum.inl j))
        (FreeAlgebra.ι k (Sum.inl j) * FreeAlgebra.ι k (Sum.inr i) +
          if i = j then 1 else 0)

/-- The `n`-th Weyl algebra `A_n(k)` over a commutative ring `k`. -/
abbrev WeylAlgebra (k : Type*) [CommRing k] (n : ℕ) : Type _ :=
  RingQuot (WeylRel k n)

/-- The invariant subalgebra `A_n(k)^G` fixed pointwise by a subgroup `G ≤ Aut_k(A_n(k))`. -/
def invariantSubalgebra (k : Type*) [CommRing k] (n : ℕ)
    (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)) :
    Subalgebra k (WeylAlgebra k n) where
  carrier := {a | ∀ g ∈ G, g a = a}
  mul_mem' {a b} ha hb g hg :=
    (map_mul g a b).trans (congrArg₂ (· * ·) (ha g hg) (hb g hg))
  one_mem' g _ := map_one g
  add_mem' {a b} ha hb g hg :=
    (map_add g a b).trans (congrArg₂ (· + ·) (ha g hg) (hb g hg))
  zero_mem' g _ := map_zero g
  algebraMap_mem' r g _ := g.commutes r

/-- Does there exist an algebraically closed field `k` of characteristic zero, an integer `n ≥ 1`,
and a nontrivial finite subgroup `G ≤ Aut_k(A_n(k))` such that `A_n(k)` is a finitely generated
free left module over the invariant subalgebra `A_n(k)^G`? -/
theorem main :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharZero k) (n : ℕ) (_ : 1 ≤ n)
      (G : Subgroup (WeylAlgebra k n ≃ₐ[k] WeylAlgebra k n)),
      Finite G ∧ Nontrivial G ∧
      Module.Free (invariantSubalgebra k n G) (WeylAlgebra k n) ∧
      Module.Finite (invariantSubalgebra k n G) (WeylAlgebra k n) := by
  sorry

end OMA.S_mo_459677
