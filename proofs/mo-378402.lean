import OMAStatements.S_mo_378402
import Mathlib

theorem W202.sum_mod2 (q : ℕ) (hq : q % 2 = 1) : ∀ k : ℕ,
    (∑ i ∈ Finset.range (k + 1), q ^ i) % 2 = (k + 1) % 2 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have : q ^ (k + 1) % 2 = 1 := by rw [Nat.pow_mod, hq]; simp
    omega

theorem OMA.solution : type_of% @OMA.S_mo_378402.main := by
  intro q k n hq hq4 hk4 hqn hodd hperf hn
  have hcop : Nat.Coprime (q ^ k) (n ^ 2) := Nat.Coprime.pow k 2 hqn
  have hmul : ArithmeticFunction.sigma 1 (q ^ k * n ^ 2) =
      ArithmeticFunction.sigma 1 (q ^ k) * ArithmeticFunction.sigma 1 (n ^ 2) :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hS : ArithmeticFunction.sigma 1 (q ^ k) = ∑ i ∈ Finset.range (k + 1), q ^ i :=
    ArithmeticFunction.sigma_one_apply_prime_pow hq
  generalize ArithmeticFunction.sigma 1 (n ^ 2) = N2 at *
  generalize ArithmeticFunction.sigma 1 (q ^ k) = S at *
  rw [hmul] at hperf
  have hS2 : S % 2 = 0 := by
    rw [hS, W202.sum_mod2 q (by omega) k]; omega
  have hSq : Nat.Coprime S q := by
    have h1 : S = 1 + q * ∑ i ∈ Finset.range k, q ^ i := by
      rw [hS, Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_succ, pow_zero]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    simp
  have hSqk : Nat.Coprime S (q ^ k) := Nat.Coprime.pow_right k hSq
  obtain ⟨s, hs⟩ : ∃ s, S = 2 * s := ⟨S / 2, by omega⟩
  subst hs
  have hprod : s * N2 = q ^ k * n ^ 2 := by
    have : 2 * (s * N2) = 2 * (q ^ k * n ^ 2) := by rw [← hperf]; ring
    omega
  have hoddP : (q ^ k * n ^ 2) % 2 = 1 := Nat.odd_iff.1 hodd
  have hN2odd : N2 % 2 = 1 := by
    rw [← hprod, Nat.mul_mod] at hoddP
    rcases Nat.mod_two_eq_zero_or_one N2 with h | h
    · rw [h] at hoddP; simp at hoddP
    · exact h
  have hspos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hprod; omega
    · exact h
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hoddP
    · exact h
  have hsqk : Nat.Coprime s (q ^ k) := Nat.Coprime.coprime_dvd_left (Dvd.intro_left 2 rfl) hSqk
  have hsn2 : s ∣ n ^ 2 := by
    have : s ∣ q ^ k * n ^ 2 := Dvd.intro _ hprod
    exact hsqk.dvd_of_dvd_mul_left this
  obtain ⟨D, hD⟩ := hsn2
  have hN2 : N2 = q ^ k * D := by
    have : s * N2 = s * (q ^ k * D) := by rw [hprod, hD]; ring
    exact Nat.eq_of_mul_eq_mul_left hspos this
  have hnD : n ∣ D := by
    rw [hN2] at hn
    exact (Nat.Coprime.pow_right k hqn.symm).dvd_of_dvd_mul_left hn
  obtain ⟨e, he⟩ := hnD
  have hnse : n = s * e := by
    have : n * n = n * (s * e) := by rw [← pow_two, hD, he]; ring
    exact Nat.eq_of_mul_eq_mul_left hnpos this
  have hsN2 : s ∣ N2 := by
    rw [hN2, he, hnse]
    exact Dvd.intro (q ^ k * e * e) (by ring)
  have h2 : Nat.Coprime 2 N2 := by
    rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hN2odd
  rw [Nat.Coprime.gcd_mul_left_cancel s h2, Nat.gcd_eq_left hsN2]
  omega

