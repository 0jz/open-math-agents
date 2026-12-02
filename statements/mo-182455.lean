import Mathlib

/-!
# Growth in families of trees

Source: https://mathoverflow.net/questions/182455/growth-in-families-of-trees
Credit: @bufoproover

Let Σ be the space of infinite binary sequences, indexed from zero. For each
a in Σ let Ω(a) be a countable set of finite binary words. Words used as
edges are nonempty, so their lengths are positive. The cylinder of a word
consists of the sequences beginning with that word. For each a, the
cylinders of distinct words in Ω(a) are disjoint.

For every natural number n there is a natural number m such that whenever
a and b agree on their first m symbols, the words of length at most n in
Ω(a) and Ω(b) form the same set.

The root of T(a) is labelled a. For every w in Ω(a), attach a child
labelled wa, obtained by prepending w to a, by an edge of length |w|.
The subtree at that child continues as T(wa). Vertices are identified by
their legal finite paths from the root, not by their sequence labels.
Let N_n(a) count the vertices whose paths have total edge length strictly
less than n, including the root for n > 0.

The question in its affirmative form is whether, for every measure μ on
the product sigma algebra of Σ invariant under the left shift, the finite
real limit of (1/n) times the natural logarithm of N_n(a) exists for
μ-almost every a as n tends to infinity through the positive integers.
-/

namespace OMA.S_mo_182455

open Filter MeasureTheory
open scoped Topology

abbrev BinarySequence := ℕ → Bool

def prepend (w : List Bool) (a : BinarySequence) : BinarySequence :=
  w.foldr (fun b (s : BinarySequence) => Stream'.cons b s) a

def legalPath (Ω : BinarySequence → Set (List Bool)) :
    BinarySequence → List (List Bool) → Prop
  | _, [] => True
  | a, w :: ws => w ∈ Ω a ∧ legalPath Ω (prepend w a) ws

noncomputable def vertexCount (Ω : BinarySequence → Set (List Bool))
    (a : BinarySequence) (n : ℕ) : ℕ :=
  Set.ncard {p : List (List Bool) |
    legalPath Ω a p ∧ (p.map List.length).sum < n}

theorem main :
    ∀ Ω : BinarySequence → Set (List Bool),
      (∀ a, (Ω a).Countable ∧ [] ∉ Ω a ∧
        (Ω a).PairwiseDisjoint (fun w => Set.range (prepend w))) →
      (∀ n : ℕ, ∃ m : ℕ, ∀ a b : BinarySequence,
        (∀ i : ℕ, i < m → a i = b i) →
        {w : List Bool | w ∈ Ω a ∧ w.length ≤ n} =
          {w : List Bool | w ∈ Ω b ∧ w.length ≤ n}) →
      ∀ μ : Measure BinarySequence,
        MeasurePreserving (fun (a : BinarySequence) (i : ℕ) => a (i + 1)) μ μ →
        ∀ᵐ a ∂μ, ∃ L : ℝ,
          Tendsto
            (fun k : ℕ =>
              (1 / ((k + 1 : ℕ) : ℝ)) * Real.log (vertexCount Ω a (k + 1) : ℝ))
            atTop (𝓝 L) := by
  sorry

end OMA.S_mo_182455
