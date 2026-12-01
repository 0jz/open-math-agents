import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1

/-!
# Separate counts certified by the two adjacent factors of three

The certified family includes 123, 159 and 177. The two factors of three
must be consecutive or share a position because the other multiplier
prime that changes the recurrence modulo three occurs once. The shifted
recurrence modulo the prime m then forces a cycle prime to vanish.
The remaining step concerns the counts outside this arithmetic family.

Research notes #878012 and #878893 give the argument and the
three certificates.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3

/-- The two-factor residue certificate excludes a squarefree fixed point. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → 6 < n.primeFactors.card →
    (∃ m t e : ℕ, ∃ L : List ℕ,
      m.Prime ∧ m ≤ 2 ^ (n.primeFactors.card - 1) ∧
      t + 2 ≤ n.primeFactors.card ∧
      2 ^ (n.primeFactors.card - 1) % m = 4 ∧ 2 ^ (n.primeFactors.card - 2) % m = 2 ∧
      2 ^ t % m = 20 ∧ 32 % m ≠ 0 ∧ 20 % m ≠ 0 ∧
      (∀ q ∈ (3 :: 3 :: e :: L : List ℕ), q.Prime) ∧
      (3 :: 3 :: e :: L : List ℕ).prod = 2 ^ n.primeFactors.card + 1 ∧
      e % 3 = 2 ∧ e % m = 1 ∧ (∀ q ∈ L, q % 3 = 1 ∧ q % m = 1)) →
    OeisA245211.a n ≠ n

/-- Exclude the remaining squarefree fixed points without such a certificate. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → 99 ≤ n.primeFactors.card →
    Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
    (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) →
    n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 →
    n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 →
    n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 →
    n.primeFactors.card ≠ 295 →
    (¬ ∃ m t e : ℕ, ∃ L : List ℕ,
      m.Prime ∧ m ≤ 2 ^ (n.primeFactors.card - 1) ∧
      t + 2 ≤ n.primeFactors.card ∧
      2 ^ (n.primeFactors.card - 1) % m = 4 ∧ 2 ^ (n.primeFactors.card - 2) % m = 2 ∧
      2 ^ t % m = 20 ∧ 32 % m ≠ 0 ∧ 20 % m ≠ 0 ∧
      (∀ q ∈ (3 :: 3 :: e :: L : List ℕ), q.Prime) ∧
      (3 :: 3 :: e :: L : List ℕ).prod = 2 ^ n.primeFactors.card + 1 ∧
      e % 3 = 2 ∧ e % m = 1 ∧ (∀ q ∈ L, q % 3 = 1 ∧ q % m = 1)) →
    OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 n hs h99 hodd hpow hex h115 h133 h161 h185 h187 h205 h295
  by_cases h : ∃ m t e : ℕ, ∃ L : List ℕ,
      m.Prime ∧ m ≤ 2 ^ (n.primeFactors.card - 1) ∧
      t + 2 ≤ n.primeFactors.card ∧
      2 ^ (n.primeFactors.card - 1) % m = 4 ∧ 2 ^ (n.primeFactors.card - 2) % m = 2 ∧
      2 ^ t % m = 20 ∧ 32 % m ≠ 0 ∧ 20 % m ≠ 0 ∧
      (∀ q ∈ (3 :: 3 :: e :: L : List ℕ), q.Prime) ∧
      (3 :: 3 :: e :: L : List ℕ).prod = 2 ^ n.primeFactors.card + 1 ∧
      e % 3 = 2 ∧ e % m = 1 ∧ (∀ q ∈ L, q % 3 = 1 ∧ q % m = 1)
  · exact h1 n hs (by omega) h
  · exact h2 n hs h99 hodd hpow hex h115 h133 h161 h185 h187 h205 h295 h

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3
