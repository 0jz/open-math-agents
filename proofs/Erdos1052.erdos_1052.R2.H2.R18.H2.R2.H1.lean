import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2

/-!
# Proof of `Erdos1052.erdos_1052.R2.H2.R18.H2.R2.H1`

For odd `C` coprime to `7 * 43`, the prime `7` appears with exact exponent `3` in
`b = 2 ^ a * (7 ^ 3 * C)`, so `1 + 7 ^ 3 = 344 = 8 * 43` divides the unitary divisor sum `u`.
Since `43` is prime and does not divide `2 * b`, the balance equation
`u * ∏ p ∈ S, (1 + p) = (2 * b) * ∏ p ∈ S, p` forces `43 ∣ ∏ p ∈ S, p`, hence `43 ∈ S`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2.H1 := by
  intro C a S hC hcop b u hS hbal
  have hCpos : 0 < C := hC.pos
  have hb0 : b ≠ 0 := by dsimp [b]; positivity
  have h7C : Nat.Coprime 7 C := hcop.coprime_dvd_left (by decide : 7 ∣ 7 * 43)
  have h43C : Nat.Coprime 43 C := hcop.coprime_dvd_left (by decide : 43 ∣ 7 * 43)
  have h7dvd : 7 ∣ b := ⟨2 ^ a * (7 ^ 2 * C), by dsimp [b]; ring⟩
  have h7mem : 7 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7dvd, hb0⟩
  have h7notC : ¬ 7 ∣ C := fun h => by
    have hd := Nat.dvd_gcd (dvd_refl 7) h
    rw [h7C.gcd_eq_one] at hd
    omega
  have hfactC : C.factorization 7 = 0 := Nat.factorization_eq_zero_of_not_dvd h7notC
  have hfact2 : (2 ^ a).factorization 7 = 0 := by
    rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 2)]
    simp
  have hfact7 : (7 ^ 3).factorization 7 = 3 := by
    rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 7)]
    simp
  have hfact_b : b.factorization 7 = 3 := by
    have hb_eq : b = 2 ^ a * (7 ^ 3 * C) := rfl
    rw [hb_eq, Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) hCpos.ne',
      Finsupp.add_apply, Finsupp.add_apply, hfact2, hfact7, hfactC]
    rfl
  have h344dvd : 1 + 7 ^ b.factorization 7 ∣ u :=
    Finset.dvd_prod_of_mem (fun q => 1 + q ^ b.factorization q) h7mem
  rw [hfact_b] at h344dvd
  have h43u : 43 ∣ u := dvd_trans (by decide : 43 ∣ 1 + 7 ^ 3) h344dvd
  have h43rhs : 43 ∣ (2 * b) * ∏ p ∈ S, p := hbal ▸ dvd_mul_of_dvd_left h43u _
  have h43prime : Nat.Prime 43 := by decide
  have h43not2 : ¬ 43 ∣ 2 := by decide
  have h43not7 : ¬ 43 ∣ 7 := by decide
  have h43notC : ¬ 43 ∣ C := fun h => by
    have hd := Nat.dvd_gcd (dvd_refl 43) h
    rw [h43C.gcd_eq_one] at hd
    omega
  have h43not2b : ¬ 43 ∣ 2 * b := by
    intro h
    dsimp [b] at h
    rcases h43prime.dvd_mul.mp h with h1 | h1
    · exact h43not2 h1
    · rcases h43prime.dvd_mul.mp h1 with h2 | h2
      · exact h43not2 (h43prime.dvd_of_dvd_pow h2)
      · rcases h43prime.dvd_mul.mp h2 with h3 | h3
        · exact absurd h3 (by decide)
        · exact h43notC h3
  have h43prod : 43 ∣ ∏ p ∈ S, p := (h43prime.dvd_mul.mp h43rhs).resolve_left h43not2b
  obtain ⟨p, hpS, h43p⟩ := (h43prime.prime.dvd_finsetProd_iff id).mp h43prod
  have heq : 43 = p := ((Nat.dvd_prime (hS p hpS)).mp h43p).resolve_left (by decide)
  exact heq ▸ hpS
