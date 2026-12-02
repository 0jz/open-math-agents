import Mathlib

/-!
# Intersections of open sets and α-favorable spaces

Source: https://mathoverflow.net/questions/163875
Credit: @bufoproover

Question 1 asks for a name or characterization of u.i.-spaces: topological
spaces in which every open ultrafilter has nonempty intersection. The
closed-cover characterization is that these are exactly the strongly
S-closed spaces, also called contra-compact spaces: every cover by closed
sets has a finite subcover.

An open ultrafilter is a maximal proper filter on the lattice of open
subsets ordered by inclusion. Proper means that the empty open set is
excluded. The intersection is of the open sets themselves, not their
closures. A cover is an arbitrary family of closed subsets whose union is
the whole space, and a finite subcover is a finite subfamily with the same
union. No separation or nonemptiness assumption is imposed on the space.
-/

namespace OMA.S_mo_163875

theorem main :
    ∀ (X : Type*) [TopologicalSpace X],
      (∀ F : Order.PFilter (TopologicalSpace.Opens X),
        Order.Ideal.IsMaximal F.dual →
          ∃ x : X, ∀ U : TopologicalSpace.Opens X, U ∈ F → x ∈ (U : Set X)) ↔
      (∀ C : Set (Set X), (∀ s ∈ C, IsClosed s) → Set.sUnion C = Set.univ →
        ∃ D : Set (Set X), D ⊆ C ∧ D.Finite ∧ Set.sUnion D = Set.univ) := by
  sorry

end OMA.S_mo_163875
