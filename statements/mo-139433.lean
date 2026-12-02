import Mathlib

/-!
# Is a closed set with orbit capacity zero automatically thin?

Source: https://mathoverflow.net/questions/139433
Credit: @bufoproover

Let G be a countably infinite amenable discrete group acting continuously,
freely, and minimally on a topological space X. Freeness means that only the
identity can fix a point, and minimality means that every orbit is dense.

For a closed set A and an open set U, say that U dominates A if there are
finitely many open sets Vᵢ covering A and elements gᵢ of G such that the
images gᵢ • Vᵢ are pairwise disjoint and each is contained in U. The family
is indexed by `Fin M`, so its indices run from 0 to M - 1 instead of from
1 to M. The open sets need not themselves be disjoint or nonempty, and the
group elements need not be distinct. A closed set is thin if every nonempty
open set dominates it.

Choose a left Følner sequence F indexed by the natural numbers starting at
zero. Its terms are nonempty finite subsets of G, and for each g in G the
ratio of the size of the symmetric difference of gFₙ and Fₙ to the size of
Fₙ tends to zero. The choice of such a sequence supplies the amenability
hypothesis. For a subset E of X, its orbit capacity is the limsup, as n tends
to infinity, of 1 / |Fₙ| times the supremum over x in X of the sum over g in
Fₙ of the indicator of E at g • x. The supremum is taken in the reals, with
value zero when X is empty.

The question asks whether every closed E with orbit capacity zero is thin.
The statement below records the affirmative implication with the hypotheses
as written. The source does not impose compactness; without it the implication
is false, as seen by taking the translation action of ℤ on discrete ℤ,
E = {0, 1}, and U = {0}.
-/

namespace OMA.S_mo_139433

open scoped Pointwise

def IsFolnerSequence {G : Type*} [Group G] (F : ℕ → Finset G) : Prop := by
  classical
  exact (∀ n, (F n).Nonempty) ∧
    ∀ g : G, Filter.Tendsto
      (fun n =>
        ((symmDiff ((F n).image (fun h => g * h)) (F n)).card : ℝ) /
          ((F n).card : ℝ))
      Filter.atTop (nhds (0 : ℝ))

noncomputable def orbitCapacity {G : Type*} {X : Type*} [SMul G X]
    (F : ℕ → Finset G) (E : Set X) : ℝ :=
  Filter.limsup
    (fun n => (1 / ((F n).card : ℝ)) *
      (⨆ x : X, (F n).sum (fun g => E.indicator (fun _ : X => (1 : ℝ)) (g • x))))
    Filter.atTop

def IsDominatedBy (G : Type*) {X : Type*} [TopologicalSpace X] [SMul G X]
    (A U : Set X) : Prop :=
  ∃ (M : ℕ) (V : Fin M → Set X) (g : Fin M → G),
    (∀ i, IsOpen (V i)) ∧
    (A ⊆ ⋃ i, V i) ∧
    (∀ i, g i • V i ⊆ U) ∧
    Pairwise (fun i j => Disjoint (g i • V i) (g j • V j))

def IsThin (G : Type*) {X : Type*} [TopologicalSpace X] [SMul G X]
    (A : Set X) : Prop :=
  IsClosed A ∧
    ∀ U : Set X, IsOpen U → U.Nonempty → IsDominatedBy G A U

theorem main :
    ∀ (G : Type*) (X : Type*) [Group G] [Countable G] [Infinite G]
      [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
      [MulAction.IsMinimal G X],
      (∀ (g : G) (x : X), g • x = x → g = 1) →
      ∀ (F : ℕ → Finset G), IsFolnerSequence F →
      ∀ (E : Set X), IsClosed E → orbitCapacity F E = 0 → IsThin G E := by
  sorry

end OMA.S_mo_139433
