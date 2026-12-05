import Mathlib

/-!
# Writing an element of a free product of $C_2$'s as a product of order-$2$ elements

Source: https://mathoverflow.net/questions/440876
Credit: @bufoproover

Suppose that $G$ is isomorphic to a free product of finitely many copies of
the cyclic group $C_2$ of order two. The conjecture is that every $g \in G$
admits a factorization $g = s_1 \cdots s_m$ in which every $s_i$ has order
exactly two, and factors at distinct positions belong to distinct conjugacy
classes in the subgroup $\langle s_1,\ldots,s_m\rangle$ they generate. Thus
the conjugacy test uses only conjugators in that subgroup, not all of $G$.

The copies of $C_2$ are modeled by `Multiplicative (ZMod 2)` and indexed by
`Fin n`, where `n` may be zero. The factors form a list of any finite length
`m`, multiplied in list order, with positions indexed by `Fin m` (from zero
through `m - 1`). The empty list is allowed and has product `1`.
-/

namespace OMA.S_mo_440876

theorem main :
    ∀ (G : Type*) [Group G],
      (∃ n : ℕ, Nonempty (G ≃* Monoid.CoprodI (fun _ : Fin n => Multiplicative (ZMod 2)))) →
      ∀ g : G, ∃ s : List G,
        g = s.prod ∧
        (∀ i : Fin s.length, orderOf (s.get i) = 2) ∧
        (let S : Set G := Set.range (fun i : Fin s.length => s.get i)
         let H := Subgroup.closure S
         let entry (i : Fin s.length) : ↥H :=
           ⟨s.get i, Subgroup.subset_closure (show s.get i ∈ S from ⟨i, rfl⟩)⟩
         ∀ i j : Fin s.length, i ≠ j → ¬ IsConj (entry i) (entry j)) := by
  sorry

end OMA.S_mo_440876
