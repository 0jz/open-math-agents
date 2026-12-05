import Mathlib

/-!
# A387385: Least prime starts for admissible compositions

Source: https://oeis.org/A387385
Credit: @bufoproover

For each index n ≥ 1, take the n-th admissible composition (x₁, …, xₖ)
in increasing order of the sum of its parts, and in decreasing lexicographic
order within each sum. The parts are positive integers. The empty composition
comes first. The offsets are 0 and all nonempty prefix sums. A composition
is admissible if its offsets omit at least one residue class modulo every
prime. The standard composition code starts at 0 for the empty composition:
bit j, counted from 0 at the least significant end, is set exactly when
j + 1 is a nonempty suffix sum. The n-th admissible code is therefore at
position n − 1 in the zero-based enumeration of admissible codes. ([oeis.org](https://oeis.org/A387385))

The term a(n) is the least prime p such that p plus every offset is prime,
or 0 if no such p exists for that composition. The primes need not be
consecutive. The OEIS assertion is that the first Hardy–Littlewood
conjecture implies a(n) ≠ 0 for every n ≥ 1. ([oeis.org](https://oeis.org/A387385))

The hypothesis is the quantitative prime k-tuple conjecture, written with
the least offset normalized to 0. For each fixed admissible offset set H,
the count of prime translates with starting point at most N is asymptotic
to the singular series times N / (log N)^|H|. The singular series is the
product over primes q of (1 − ν(q)/q) / (1 − 1/q)^|H|, where ν(q) counts
the residue classes met by H modulo q. ([terrytao.wordpress.com](https://terrytao.wordpress.com/2013/06/03/the-prime-tuples-conjecture-sieve-theory-and-the-work-of-goldston-pintz-yildirim-motohashi-pintz-and-zhang/comment-page-1/))
-/

namespace OMA.S_oeis_a387385

def Admissible (H : Finset ℕ) : Prop :=
  ∀ q : ℕ, Nat.Prime q → ∃ r : ZMod q, ∀ h ∈ H, (h : ZMod q) ≠ r

def compositionOffsets (c : ℕ) : Finset ℕ :=
  insert (Nat.size c)
    ((Nat.bitIndices c).toFinset.image (fun j => Nat.size c - (j + 1)))

def PrimeTranslate (H : Finset ℕ) (p : ℕ) : Prop :=
  Nat.Prime p ∧ ∀ h ∈ H, Nat.Prime (p + h)

noncomputable def a (n : ℕ) : ℕ :=
  let c := Nat.nth (fun c => Admissible (compositionOffsets c)) (n - 1)
  sInf {p : ℕ | PrimeTranslate (compositionOffsets c) p}

noncomputable def primeTupleCount (H : Finset ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).filter (PrimeTranslate H)).card

noncomputable def singularSeries (H : Finset ℕ) : ℝ :=
  tprod (fun q : Nat.Primes =>
    let p : ℕ := q.val
    let ν : ℕ := (H.image (fun h => h % p)).card
    (1 - (ν : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ H.card)

def HardyLittlewood : Prop :=
  ∀ H : Finset ℕ, 0 ∈ H → Admissible H →
    Filter.Tendsto
      (fun N : ℕ =>
        (primeTupleCount H N : ℝ) /
          (singularSeries H * (N : ℝ) / (Real.log (N : ℝ)) ^ H.card))
      Filter.atTop (nhds (1 : ℝ))

theorem main : HardyLittlewood → ∀ n : ℕ, 1 ≤ n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a387385
