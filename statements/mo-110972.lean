import Mathlib

/-!
# Existence of a probability measure with confined zero measure sets

Source: https://mathoverflow.net/questions/110972
Credit: @bufoproover

Let (Ω, Σ) be a measurable space, not necessarily countably generated, and let
N be any subfamily of Σ. What conditions on N and Σ guarantee the existence
of a nonatomic probability measure μ on Σ, with values in [0, 1], such that
every measurable E with μ(E) = 0 belongs to N? Membership in N does not
require μ(E) = 0.

Nonatomic means that every measurable set of positive measure contains a
measurable subset of strictly smaller positive measure.

The criterion is that N contain a proper σ-ideal I of Σ for which Σ/I is
atomless and satisfies Jech’s Theorem 1.3. The conditions are expressed on
measurable representatives: two sets represent the same class if their
symmetric difference belongs to I, and the zero class consists of the sets
in I. Atomlessness means that each measurable set outside I splits into
two measurable pieces outside I. ([arxiv.org](https://arxiv.org/pdf/math/0612598))

The levels C and the sequences are indexed by natural numbers starting at
zero. The levels cover precisely the nonzero classes and are invariant
under change of representative. At level n, the bound K n excludes a family
of K n + 1 representatives whose pairwise intersections belong to I. A
sequence has order limit zero in the quotient exactly when its set limsup
belongs to I. Every sequence that avoids C n at index n must have order
limit zero, and every sequence with order limit zero must eventually avoid
each fixed level. ([arxiv.org](https://arxiv.org/pdf/math/0612598))
-/

namespace OMA.S_mo_110972

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

def IsProperSigmaIdeal (I : Set (Set Ω)) : Prop :=
  (∀ E ∈ I, MeasurableSet E) ∧
  ∅ ∈ I ∧
  Set.univ ∉ I ∧
  (∀ E F : Set Ω, MeasurableSet E → E ⊆ F → F ∈ I → E ∈ I) ∧
  (∀ A : ℕ → Set Ω, (∀ n, A n ∈ I) → (⋃ n, A n) ∈ I)

def AtomlessModulo (I : Set (Set Ω)) : Prop :=
  ∀ E : Set Ω, MeasurableSet E → E ∉ I →
    ∃ F : Set Ω, MeasurableSet F ∧ F ⊆ E ∧ F ∉ I ∧ (E \ F) ∉ I

def JechCondition (I : Set (Set Ω)) : Prop :=
  ∃ (C : ℕ → Set (Set Ω)) (K : ℕ → ℕ),
    (⋃ n, C n) = {E : Set Ω | MeasurableSet E ∧ E ∉ I} ∧
    (∀ (n : ℕ) (E F : Set Ω), MeasurableSet E → MeasurableSet F →
      symmDiff E F ∈ I → (E ∈ C n ↔ F ∈ C n)) ∧
    (∀ (n : ℕ) (A : Fin (K n + 1) → Set Ω),
      (∀ i, A i ∈ C n) → ¬ Pairwise (fun i j => A i ∩ A j ∈ I)) ∧
    (∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) →
      (∀ n, A n ∉ C n) → Filter.limsup A Filter.atTop ∈ I) ∧
    (∀ (n : ℕ) (A : ℕ → Set Ω), (∀ k, MeasurableSet (A k)) →
      Filter.limsup A Filter.atTop ∈ I →
      ∃ m : ℕ, ∀ k ≥ m, A k ∉ C n)

theorem main :
    ∀ N : Set (Set Ω), (∀ E ∈ N, MeasurableSet E) →
      ((∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
        (∀ E : Set Ω, MeasurableSet E → 0 < μ E →
          ∃ F : Set Ω, MeasurableSet F ∧ F ⊆ E ∧ 0 < μ F ∧ μ F < μ E) ∧
        (∀ E : Set Ω, MeasurableSet E → μ E = 0 → E ∈ N)) ↔
      (∃ I : Set (Set Ω), I ⊆ N ∧ IsProperSigmaIdeal I ∧
        AtomlessModulo I ∧ JechCondition I)) := by
  sorry

end OMA.S_mo_110972
