import FormalConjectures.HilbertProblems.«5»
import Mathlib

/-!
# Gleason-Montgomery-Zippin No-Small-Subgroups Reduction of Hilbert's Fifth Problem

Reduces `Hilbert5.hilbert_fifth_problem` (every Hausdorff topological group modeled on `ℝ^n`
admits a real-analytic `n`-dimensional Lie group presentation) to the two classical pillars of
the Gleason-Montgomery-Zippin (1952) solution for positive dimension `n ≥ 1`:

- `H1` (Montgomery-Zippin No Small Subgroups): every Hausdorff topological group `G` modeled on
  `ℝ^n` (`1 ≤ n`) has no small subgroups (`∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥`).
- `H2` (Gleason-Yamabe Lie Group Structure Theorem): every Hausdorff topological group `G`
  modeled on `ℝ^n` (`1 ≤ n`) with no small subgroups admits an `n`-dimensional real-analytic
  `LieGroupPresentation G n`.

In `main`, we prove the `0`-dimensional case (`n = 0`) unconditionally: any space charted on
`EuclideanSpace ℝ (Fin 0)` is discrete (since every chart domain injects into a subsingleton),
hence carries a `0`-dimensional real-analytic Lie group presentation directly.
-/

namespace OMA.R_Hilbert5_hilbert_fifth_problem_R2

open Topology
open scoped Manifold ContDiff

universe u

/-- A topological group `G` has no small subgroups (NSS) if there exists a neighborhood `U` of
the identity containing no nontrivial subgroup of `G`. -/
def HasNoSmallSubgroups (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥

private lemma discreteTopology_of_chartedSpace_zero (G : Type u) [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) G] : DiscreteTopology G := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  let e := chartAt (EuclideanSpace ℝ (Fin 0)) x
  have hmem : x ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin 0)) x
  have heq : e.source = {x} := by
    ext y
    constructor
    · intro hy
      have hinj : e y = e x := Subsingleton.elim _ _
      exact e.injOn hy hmem hinj
    · intro hy
      rwa [Set.mem_singleton_iff.mp hy]
  rw [← heq]
  exact e.open_source

private lemma lieGroupPresentation_zero (G : Type u) [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) G] :
    Nonempty (LieGroupPresentation G 0) := by
  have : DiscreteTopology G := discreteTopology_of_chartedSpace_zero G
  let : ChartedSpace (EuclideanSpace ℝ (Fin 0)) G :=
    ChartedSpace.ofDiscreteTopology (M := G) (H := EuclideanSpace ℝ (Fin 0))
  have : IsManifold (𝓡 0) ω G :=
    IsManifold.of_discreteTopology (𝕜 := ℝ) (M := G) (E := EuclideanSpace ℝ (Fin 0)) ω
  have : LieGroup (𝓡 0) ω G :=
    { contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }
  exact ⟨{ carrier := G, equiv := ContinuousMulEquiv.refl G }⟩

/-- H1: Every positive-dimensional locally Euclidean Hausdorff topological group has no small
subgroups (Montgomery-Zippin, 1952). -/
def H1 : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] {n : ℕ}, 1 ≤ n →
    [IsTopologicalGroup G] → [T2Space G] →
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] →
    HasNoSmallSubgroups G

/-- H2: Every positive-dimensional locally Euclidean Hausdorff topological group with no small
subgroups admits a real-analytic Lie group presentation (Gleason-Yamabe, 1952). -/
def H2 : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] {n : ℕ}, 1 ≤ n →
    [IsTopologicalGroup G] → [T2Space G] →
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] →
    HasNoSmallSubgroups G → Nonempty (LieGroupPresentation G n)

theorem main : H1.{u} → H2.{u} → type_of% @Hilbert5.hilbert_fifth_problem.{u} := by
  intro h1 h2 G _ _ n _ _ _
  cases n with
  | zero => exact lieGroupPresentation_zero G
  | succ m =>
    have hpos : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    exact h2 hpos (h1 hpos)

end OMA.R_Hilbert5_hilbert_fifth_problem_R2
