import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R4
import Mathlib.Tactic

/-!
# Proof of `Erdos1052.erdos_1052.R11.H2.R4.H2`

For any unitary perfect number `n` not divisible by `5` such that no odd prime factor `p ∣ n`
satisfies `p ^ n.factorization p % 5 = 4`, every odd prime factor `p ∈ n.primeFactors.erase 2`
satisfies:
1. `p ^ n.factorization p % 10 ∈ {1, 3, 7}`, since `p ^ e` is odd and `p ^ e % 5 ∈ {1, 2, 3}`.
2. If `p % 5 ∈ {2, 3}`, then `n.factorization p % 4 ≠ 2` (otherwise `p ^ e % 5 = 4`).
3. If `p % 5 = 4`, then `Even (n.factorization p)` (otherwise `p ^ e % 5 = 4`).
-/

private lemma pow_mod_five_of_mod_four_eq_two {p e : ℕ} (hp : p % 5 = 2 ∨ p % 5 = 3)
    (he : e % 4 = 2) : p ^ e % 5 = 4 := by
  have h4 : p ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod]
    rcases hp with h | h <;> rw [h]
  have h2 : p ^ 2 % 5 = 4 := by
    rw [Nat.pow_mod]
    rcases hp with h | h <;> rw [h]
  conv_lhs => rw [← Nat.div_add_mod e 4, he]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h4, one_pow, Nat.one_mod, one_mul, Nat.mod_mod,
    h2]

private lemma pow_mod_five_of_mod_two_eq_one {p e : ℕ} (hp : p % 5 = 4) (he : e % 2 = 1) :
    p ^ e % 5 = 4 := by
  have h2 : p ^ 2 % 5 = 1 := by
    rw [Nat.pow_mod, hp]
  conv_lhs => rw [← Nat.div_add_mod e 2, he]
  rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, h2, one_pow, Nat.one_mod, one_mul,
    Nat.mod_mod, hp]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H2 := by
  intro n _hn h5 hno4 p hp
  have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
  have hp_mem : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact h5 hp_dvd
  have hnot5p : ¬ 5 ∣ p := by
    intro hd
    exact hp5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp_prime).mp hd).symm
  have hnot5pe : ¬ 5 ∣ p ^ n.factorization p := fun hd =>
    hnot5p ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd)
  have hmod5_ne0 : p ^ n.factorization p % 5 ≠ 0 := by
    intro h0
    exact hnot5pe (Nat.dvd_of_mod_eq_zero h0)
  have hmod5_ne4 : p ^ n.factorization p % 5 ≠ 4 := hno4 p hp_mem hp2
  have hodd : Odd (p ^ n.factorization p) := (hp_prime.odd_of_ne_two hp2).pow
  have hmod2 : p ^ n.factorization p % 2 = 1 := Nat.odd_iff.mp hodd
  refine ⟨?_, ?_, ?_⟩
  · omega
  · intro hp23 he2
    exact hmod5_ne4 (pow_mod_five_of_mod_four_eq_two hp23 he2)
  · intro hp4
    rw [Nat.even_iff]
    by_contra hodd_e
    have he1 : n.factorization p % 2 = 1 := by omega
    exact hmod5_ne4 (pow_mod_five_of_mod_two_eq_one hp4 he1)
