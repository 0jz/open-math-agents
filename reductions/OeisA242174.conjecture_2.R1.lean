import FormalConjectures.OEIS.«242174»
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Zsigmondy-style reduction for `OeisA242174.conjecture_2`

We reduce the existence of a primitive prime divisor of the Franel numbers
`franel r n = ∑ k ∈ range (n + 1), n.choose k ^ r` for `r > 2` and sufficiently large `n`
to two independent quantitative bounds:

* `H1`: An exponential lower bound `2 ^ (r * (n / 2)) < franel r n` for large `n`
  (elementary combinatorics via the central binomial coefficient).
* `H2`: An upper bound showing the non-primitive prime-power part of `franel r n`
  (the product of `p ^ v_p(franel r n)` over primes `p` dividing some earlier `franel r k`
  with `1 ≤ k < n`) is at most `2 ^ (r * (n / 2))` for large `n`.

In `main`, we prove via unique prime factorization (`Nat.factorization_prod_pow_eq_self`)
that whenever the non-primitive part is strictly smaller than `franel r n`, there exists
a prime divisor `p ∣ franel r n` dividing no earlier `franel r k` (`1 ≤ k < n`), so the
filtered list in `primitivePrimeDivisorFranel r n` is non-empty and its head is prime (`≠ 1`).
-/

namespace OMA.R_OeisA242174_conjecture_2_R1

open OeisA242174 Finset Classical

private lemma head_filter_ne_one {r n p : ℕ} (hp_mem : p ∈ (franel r n).primeFactorsList)
    (hp_new : ∀ k, 1 ≤ k → k < n → ¬ (p ∣ franel r k)) :
    primitivePrimeDivisorFranel r n ≠ 1 := by
  unfold primitivePrimeDivisorFranel
  dsimp only
  set pred : ℕ → Bool := fun q =>
    (List.range' 1 (n - 1)).all fun k => !(q ∣ franel r k)
  have hp_pred : pred p = true := by
    simp only [pred, List.all_eq_true, List.mem_range', Bool.not_eq_true', decide_eq_false_iff_not]
    intro k hk
    rcases hk with ⟨i, hi, rfl⟩
    exact hp_new (1 + 1 * i) (by omega) (by omega)
  have hmem : p ∈ (franel r n).primeFactorsList.filter pred :=
    List.mem_filter.mpr ⟨hp_mem, hp_pred⟩
  cases hfilt : (franel r n).primeFactorsList.filter pred with
  | nil =>
    rw [hfilt] at hmem
    simp at hmem
  | cons q qs =>
    simp only [List.head?_cons, Option.getD_some]
    have hq_mem : q ∈ (franel r n).primeFactorsList := by
      have : q ∈ (franel r n).primeFactorsList.filter pred := by rw [hfilt]; simp
      exact (List.mem_filter.mp this).1
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactorsList hq_mem
    exact hq_prime.ne_one

private lemma exists_primitive_prime {r n M : ℕ} (hgt : M < franel r n)
    (hle : (∏ p ∈ (franel r n).primeFactors.filter (fun p => ∃ k ∈ Finset.Ico 1 n, p ∣ franel r k),
      p ^ (franel r n).factorization p) ≤ M) :
    ∃ p ∈ (franel r n).primeFactorsList, ∀ k, 1 ≤ k → k < n → ¬ (p ∣ franel r k) := by
  have hne0 : franel r n ≠ 0 := by omega
  by_contra hnone
  push Not at hnone
  have hsub : (franel r n).primeFactors =
      (franel r n).primeFactors.filter (fun p => ∃ k ∈ Finset.Ico 1 n, p ∣ franel r k) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨fun hp => ⟨hp, ?_⟩, fun h => h.1⟩
    have hp_list : p ∈ (franel r n).primeFactorsList :=
      (Nat.mem_primeFactorsList hne0).mpr ⟨(Nat.mem_primeFactors.mp hp).1, (Nat.mem_primeFactors.mp hp).2.1⟩
    rcases hnone p hp_list with ⟨k, hk1, hkn, hdvd⟩
    exact ⟨k, ⟨hk1, hkn⟩, hdvd⟩
  have hprod : (∏ p ∈ (franel r n).primeFactors, p ^ (franel r n).factorization p) = franel r n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hne0
  rw [← hsub, hprod] at hle
  omega

def H1 : Prop :=
  ∀ r : ℕ, 2 < r → ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → 2 ^ (r * (n / 2)) < franel r n

def H2 : Prop :=
  ∀ r : ℕ, 2 < r → ∃ N₂ : ℕ, ∀ n : ℕ, N₂ ≤ n →
    (∏ p ∈ (franel r n).primeFactors.filter (fun p => ∃ k ∈ Finset.Ico 1 n, p ∣ franel r k),
      p ^ (franel r n).factorization p) ≤ 2 ^ (r * (n / 2))

theorem main : H1 → H2 → type_of% @OeisA242174.conjecture_2 := by
  intro h1 h2 r hr
  rcases h1 r hr with ⟨N₁, hN₁⟩
  rcases h2 r hr with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hgt : 2 ^ (r * (n / 2)) < franel r n := hN₁ n (le_trans (le_max_left _ _) hn)
  have hle : (∏ p ∈ (franel r n).primeFactors.filter (fun p => ∃ k ∈ Finset.Ico 1 n, p ∣ franel r k),
      p ^ (franel r n).factorization p) ≤ 2 ^ (r * (n / 2)) :=
    hN₂ n (le_trans (le_max_right _ _) hn)
  rcases exists_primitive_prime hgt hle with ⟨p, hp_mem, hp_new⟩
  exact head_filter_ne_one hp_mem hp_new

end OMA.R_OeisA242174_conjecture_2_R1
