import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H1_R1

/-!
# Proof of `Erdos1052.erdos_1052.R4.H1.R1.H3.R2.H1.R1.H1`

Factor `n ≠ 0` into its retained prime-power part `M₁` (covering `r = 2` and primes with
`n.factorization r ≥ 2`) and its deleted simple odd prime part `M₂` (primes `p ≠ 2` with
`n.factorization p = 1`). If `a ∣ 2 * n = (2 * M₁) * M₂` does not divide `2 * M₁`, then `a`
cannot be coprime to `M₂`, so some simple odd prime factor `p` of `n` divides `a`.
-/

open scoped Classical Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H1_R1.H1 := by
  intro n a hn hdvd hnotdvd
  classical
  let P : ℕ → Prop := fun r => r = 2 ∨ 2 ≤ n.factorization r
  let S₁ : Finset ℕ := n.primeFactors.filter P
  let S₂ : Finset ℕ := n.primeFactors.filter (fun r => ¬ P r)
  let M₁ : ℕ := ∏ r ∈ S₁, r ^ n.factorization r
  let M₂ : ℕ := ∏ r ∈ S₂, r ^ n.factorization r
  have hprod_all : ∏ r ∈ n.primeFactors, r ^ n.factorization r = n := by
    have h := Nat.factorization_prod_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h
  have hprod : M₁ * M₂ = n := by
    calc M₁ * M₂
        = ∏ r ∈ n.primeFactors, r ^ n.factorization r :=
            Finset.prod_filter_mul_prod_filter_not n.primeFactors P (fun r => r ^ n.factorization r)
      _ = n := hprod_all
  by_contra hno
  push Not at hno
  have hcop : Nat.Coprime a M₂ := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    obtain ⟨hp_mem, hp_notP⟩ := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_ne2 : p ≠ 2 := fun h => hp_notP (Or.inl h)
    have hp_pos : 0 < n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (by rw [Nat.support_factorization]; exact hp_mem))
    have hp_lt2 : n.factorization p < 2 := by
      have : ¬ 2 ≤ n.factorization p := fun h => hp_notP (Or.inr h)
      omega
    have hp_eq1 : n.factorization p = 1 := by omega
    have hndvd : ¬ p ∣ a := hno p hp_mem hp_ne2 hp_eq1
    exact ((hp_prime.coprime_iff_not_dvd.mpr hndvd).symm).pow_right _
  have hdvd' : a ∣ (2 * M₁) * M₂ := by
    simpa [← hprod, mul_assoc] using hdvd
  exact hnotdvd (hcop.dvd_of_dvd_mul_right hdvd')
