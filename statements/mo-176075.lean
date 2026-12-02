import Mathlib

/-!
# Separation of topological group elements by invariant neighbourhooods

Source: https://mathoverflow.net/questions/176075
Credit: @bufoproover

Let `G` be a Hausdorff topological group with identity `1`. Two elements are
invariantly separated if they lie in disjoint open sets, each invariant under
conjugation by every element of `G`. Let `K` be the set of elements that cannot
be invariantly separated from `1`. Equivalently, `K` is the intersection of all
closed conjugation-invariant neighbourhoods of `1`. In the real `ax + b` group,
for example, `K` consists of the translations.

Can `K` differ from `{1}` while `K ∩ U = {1}` for some neighbourhood `U` of `1`?
Here a neighbourhood is any set containing an open set containing `1`, and
`U` need not be conjugation-invariant. Isolating `1` in `K` ensures that no
nonidentity conjugacy class has `1` in its closure, so the question asks whether
invariant separation can nevertheless fail. The statement gives the affirmative
answer. The source particularly welcomes a locally compact example, but does
not require local compactness.
-/

namespace OMA.S_mo_176075

def invariantKernel (G : Type*) [Group G] [TopologicalSpace G] : Set G :=
  Set.sInter {V : Set G | IsClosed V ∧ V ∈ nhds (1 : G) ∧
    ∀ g x : G, x ∈ V → g * x * g⁻¹ ∈ V}

theorem main :
    ∃ (G : Type*) (grp : Group G) (top : TopologicalSpace G),
      letI : Group G := grp
      letI : TopologicalSpace G := top
      IsTopologicalGroup G ∧ T2Space G ∧
        invariantKernel G ≠ ({1} : Set G) ∧
        ∃ U : Set G, U ∈ nhds (1 : G) ∧ invariantKernel G ∩ U = ({1} : Set G) := by
  sorry

end OMA.S_mo_176075
