import Mathlib

/-!
# Which cocompact subgroups of $G$ do contain a cocompact normal subgroup of $G$?

Source: https://mathoverflow.net/questions/140990
Credit: @bufoproover

Let $G$ be a locally compact group and let $H$ be a cocompact or, more
generally, a cofinite subgroup of $G$. Is there a criterion for $H$ to
contain a cocompact normal subgroup of $G$? Independently of $H$, when
does $G$ possess a cocompact normal subgroup? Is there a non-obvious
example, for instance with $G$ nonabelian and noncompact? The source
permits restricting to Lie groups, but no such restriction is made here.

Locally compact groups are taken to be Hausdorff. A cocompact subgroup
is closed and its left coset space is compact in the quotient topology.
A cofinite subgroup is closed and its left coset space carries a nonzero
finite regular Borel measure invariant under the left action of $G$.

For the question about $H$, containment need not be strict. The criterion
is compactness of the quotient by the normal core of $H$, the intersection
of its conjugates. For the independent question, $G$ itself always
qualifies, so the nontrivial reading asks for a proper subgroup. The
criterion for this reading is the existence of a continuous unitary
representation of positive finite dimension that is not identically
the identity and passes the following finite covering test: for every
open identity neighborhood $U$ in $G$, finitely many left translates
of the image of $U$ by representation values cover the entire image.
The target is the group of complex unitary matrices with the entrywise
topology, and the rows and columns are indexed from zero to one less
than the dimension.

For the example, a proper cocompact normal subgroup in a nonabelian,
noncompact locally compact group counts as a solution. One example is
the kernel of the first-coordinate map from the real Heisenberg group
to the additive group of real numbers modulo the integers.
-/

namespace OMA.S_mo_140990

open MeasureTheory

def IsCofinite {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) : Prop :=
  letI : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
  IsClosed (H : Set G) ∧
    ∃ μ : Measure (G ⧸ H),
      μ ≠ 0 ∧ IsFiniteMeasure μ ∧ μ.Regular ∧ SMulInvariantMeasure G (G ⧸ H) μ

def IsCocompact {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) : Prop :=
  IsClosed (H : Set G) ∧ CompactSpace (G ⧸ H)

def HasFiniteCoverUnitaryRepresentation (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ n : ℕ, 0 < n ∧
    ∃ ρ : G →* Matrix.unitaryGroup (Fin n) ℂ,
      Continuous (ρ : G → Matrix.unitaryGroup (Fin n) ℂ) ∧
        (∃ g : G, ρ g ≠ 1) ∧
        (∀ U : Set G, IsOpen U → (1 : G) ∈ U →
          ∃ F : Set G, F.Finite ∧
            ∀ g : G, ∃ a ∈ F, ∃ u ∈ U, ρ g = ρ (a * u))

theorem main :
    (∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [T2Space G] [LocallyCompactSpace G],
      (∀ H : Subgroup G, (IsCocompact H ∨ IsCofinite H) →
        ((∃ N : Subgroup G, N ≤ H ∧ N.Normal ∧ IsCocompact N) ↔
          CompactSpace (G ⧸ H.normalCore))) ∧
      ((∃ N : Subgroup G, N ≠ ⊤ ∧ N.Normal ∧ IsCocompact N) ↔
        HasFiniteCoverUnitaryRepresentation G)) ∧
    (∃ (G : Type) (grp : Group G) (topology : TopologicalSpace G),
      letI : Group G := grp
      letI : TopologicalSpace G := topology
      IsTopologicalGroup G ∧ T2Space G ∧ LocallyCompactSpace G ∧
        ¬ IsMulCommutative G ∧ ¬ CompactSpace G ∧
        (∃ N : Subgroup G, N ≠ ⊤ ∧ N.Normal ∧ IsCocompact N)) := by
  sorry

end OMA.S_mo_140990
