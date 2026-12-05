import Mathlib

/-!
# Distribution of longest run locations in a random string

Source: https://mathoverflow.net/questions/302342
Credit: @bufoproover

Let x be uniformly distributed over the n-bit strings. At each starting
index, read the full n-bit cyclic shift beginning there and count its
leading zeros. Every index is included, even one inside a longer run or
one starting with a 1. On the all-zero string every count is n. Form I
by ranking the starts by decreasing count, breaking ties by increasing
lexicographic order of the shifted words, with 0 before 1. For identical
shifted words, which the lexicographic rule does not distinguish, use
increasing starting index. Both the indices and the ranks are numbered
from 0 through n − 1.

For each sufficiently large n, can one choose a subset of ranks, fixed
before sampling x, such that the corresponding subsequence S of I has
size n/polylog(n) and H(S) > |S| h(n)? The entries of S retain their
relative order in I; they are neither treated as an unordered set nor
sorted by their numerical starting indices. H(S) is the joint Shannon
entropy in bits of this ordered subsequence, with zero-probability
outcomes contributing zero.

All logarithms are base 2. The size condition means that |S| lies between
positive constant multiples of n/(log n)^a for some fixed real a > 0.
The requested rate alternatives are h(n) ≥ (log n)^ε for some fixed
ε > 0, or even h(n) = Ω(log log n), meaning h(n) ≥ c log log n for
some fixed c > 0. Both rate comparisons are eventual.
-/

namespace OMA.S_mo_302342

def cyclicWord {n : ℕ} (x : Fin n → Bool) (i : Fin n) : List Bool :=
  (List.ofFn x).rotate i.val

def leadingZeros (w : List Bool) : ℕ :=
  (w.takeWhile (fun b => !b)).length

def startsLE {n : ℕ} (x : Fin n → Bool) (i j : Fin n) : Prop :=
  let u := cyclicWord x i
  let v := cyclicWord x j
  leadingZeros v < leadingZeros u ∨
    (leadingZeros u = leadingZeros v ∧
      (List.Lex (fun a b : Bool => a = false ∧ b = true) u v ∨
        (u = v ∧ i ≤ j)))

noncomputable def rankedStarts {n : ℕ} (x : Fin n → Bool) : List (Fin n) := by
  classical
  exact (List.finRange n).mergeSort (fun i j => decide (startsLE x i j))

noncomputable def selectedStarts {n : ℕ} (R : Finset (Fin n))
    (x : Fin n → Bool) : List (Fin n) :=
  let ranks := R.image (fun r => r.val)
  ((rankedStarts x).zipIdx.filter (fun p => decide (p.2 ∈ ranks))).map Prod.fst

noncomputable def uniformEntropyBits {α β : Type*} [Fintype α] (f : α → β) : ℝ := by
  classical
  let inputs : Finset α := Finset.univ
  exact ((inputs.image f).sum (fun y =>
    Real.negMulLog (((inputs.filter (fun x => f x = y)).card : ℝ) /
      (inputs.card : ℝ)))) / Real.log 2

def HasEntropyRate (h : ℕ → ℝ) : Prop :=
  ∃ a c₁ c₂ : ℝ, 0 < a ∧ 0 < c₁ ∧ 0 < c₂ ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ R : Finset (Fin n),
        let scale := (n : ℝ) / Real.rpow (Real.logb 2 (n : ℝ)) a
        c₁ * scale ≤ (R.card : ℝ) ∧
          (R.card : ℝ) ≤ c₂ * scale ∧
          (R.card : ℝ) * h n < uniformEntropyBits (selectedStarts R)

theorem main :
    ∃ h : ℕ → ℝ, HasEntropyRate h ∧
      ((∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          Real.rpow (Real.logb 2 (n : ℝ)) ε ≤ h n) ∨
       (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          c * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ h n)) := by
  sorry

end OMA.S_mo_302342
