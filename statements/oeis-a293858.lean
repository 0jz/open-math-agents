import Mathlib

/-!
# A293858: Record numbers of primes skipped before a Goldbach pair

Source: https://oeis.org/A293858
Credit: @bufoproover

Assume the strong Goldbach conjecture: every even natural number greater than
2 is the sum of two primes, which may be equal. For each such number n, let
m = n / 2. Test primes at most m in decreasing order, without skipping any
candidate, and stop at the first prime q for which n - q is prime. The
intended descent in A293858 counts only the primes tested before q, not q
itself. In particular, if m is prime, the search stops at m and the count is
zero. For n = 16 the counted list is [7] and the stopping prime is 5. ([oeis.org](https://oeis.org/A293858))

The claim is that the descent exists and its length L agrees with the
prime-counting formula: zero when m is prime, and otherwise
π(m - 1) - π(q + 1), where π(x) counts primes at most x. The counted list
is indexed by 1 through L in words and by Fin L in Lean, with index i - 1
representing position i. Length zero is allowed. All arithmetic is on
natural numbers; the formula uses 0 as the default for q only if no
stopping prime exists, and that default is not a successful stop. ([oeis.org](https://oeis.org/A293858))

The terms of A293858 are the even numbers n, in increasing order, at
which L is positive and strictly exceeds the count for every earlier
even number greater than 2. Thus the sequence lists record-setting n,
not the record lengths, and ties are not new records. ([oeis.org](https://oeis.org/A293858))
-/

namespace OMA.S_oeis_a293858

noncomputable def stoppingPrime (n : ℕ) : ℕ :=
  ((Nat.primesBelow (n / 2 + 1)).filter (fun q => Nat.Prime (n - q))).sup id

noncomputable def skipCount (n : ℕ) : ℕ :=
  let m := n / 2
  if Nat.Prime m then 0
  else Nat.primeCounting (m - 1) - Nat.primeCounting (stoppingPrime n + 1)

def HasDescent (n L : ℕ) : Prop :=
  let m := n / 2
  ∃ (q : ℕ) (P : Fin L → ℕ),
    q ≤ m ∧ Nat.Prime q ∧ Nat.Prime (n - q) ∧
    StrictAnti P ∧
    (∀ i : Fin L, q < P i ∧ P i < m ∧
      Nat.Prime (P i) ∧ ¬ Nat.Prime (n - P i)) ∧
    (∀ p : ℕ, q < p → p ≤ m → Nat.Prime p → ∃ i : Fin L, P i = p)

def IsRecord (n : ℕ) : Prop :=
  Even n ∧ 2 < n ∧ 0 < skipCount n ∧
    ∀ k : ℕ, Even k → 2 < k → k < n → skipCount k < skipCount n

theorem main :
    (∀ n : ℕ, Even n → 2 < n →
      ∃ a b : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ a + b = n) →
    (∀ n : ℕ, Even n → 2 < n →
      ∀ L : ℕ, HasDescent n L ↔ L = skipCount n) ∧
    (∀ n : ℕ, IsRecord n ↔
      Even n ∧ 2 < n ∧
        ∃ L : ℕ, HasDescent n L ∧ 0 < L ∧
          ∀ k : ℕ, Even k → 2 < k → k < n →
            ∀ K : ℕ, HasDescent k K → K < L) := by
  sorry

end OMA.S_oeis_a293858
