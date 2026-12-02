import Mathlib

/-!
# Embedding dimension gaps in sparse codes

Source: https://arxiv.org/abs/2309.14862
Credit: @bufoproover

Conjecture 16. For every integer `d ≥ 1`, there exists a Steiner triple code
whose open embedding dimension is at least `d`. ([par.nsf.gov](https://par.nsf.gov/servlets/purl/10542997))

The label set `[n] = {1, …, n}` is represented by `Fin n`, with label `i + 1`
represented by index `i`. A Steiner triple system on these labels is a
collection of three-element blocks such that each pair of distinct labels
belongs to exactly one block. Its Steiner triple code consists of the blocks,
all singleton codewords, and the empty codeword, with no other codewords.

An open convex realization in dimension `k` assigns one open convex subset of
the entire Euclidean space `ℝᵏ` to each label. A codeword occurs exactly when
some point belongs to all sets indexed by that word and to none of the other
sets. The collection of all such exact membership patterns must equal the code.
The lower bound excludes realizations in every natural-number dimension
`k < d`, including dimension zero, and does not require a realization in any
dimension.
-/

namespace OMA.S_arxiv_2309_14862

def IsSteinerTripleSystem {n : ℕ} (B : Finset (Finset (Fin n))) : Prop :=
  (∀ b ∈ B, b.card = 3) ∧
    (∀ i j : Fin n, i ≠ j →
      ∃! b : Finset (Fin n), b ∈ B ∧ i ∈ b ∧ j ∈ b)

def steinerTripleCode {n : ℕ} (B : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  insert ∅ (B ∪ Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))))

def HasOpenConvexRealization {n : ℕ} (C : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  ∃ U : Fin n → Set (EuclideanSpace ℝ (Fin k)),
    (∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) ∧
      {σ : Finset (Fin n) |
        ∃ x : EuclideanSpace ℝ (Fin k), ∀ i : Fin n, x ∈ U i ↔ i ∈ σ} =
          (C : Set (Finset (Fin n)))

theorem main :
    ∀ d : ℕ, 1 ≤ d →
      ∃ (n : ℕ) (B : Finset (Finset (Fin n))),
        IsSteinerTripleSystem B ∧
          ∀ k : ℕ, k < d → ¬ HasOpenConvexRealization (steinerTripleCode B) k := by
  sorry

end OMA.S_arxiv_2309_14862
