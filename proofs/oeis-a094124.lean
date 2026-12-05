import OMAStatements.S_oeis_a094124

open OMA.S_oeis_a094124

theorem OMA.solution : type_of% @OMA.S_oeis_a094124.main := by
  intro q hq hqOdd
  have := hq.two_le
  obtain ⟨b, hb, hbPos⟩ : ∃ b, (∀ k, 2 ≤ k → k ≤ q + 1 → k ∣ b) ∧ 0 < b :=
    ⟨_, fun k h h' => Nat.dvd_factorial (by omega) h', Nat.factorial_pos _⟩
  have hex : ∃ p, b + 2 ≤ p ∧ p.Prime := Nat.exists_infinite_primes _
  obtain ⟨p, ⟨hpLower, hpPrime⟩, hmin⟩ : ∃ p, (b + 2 ≤ p ∧ p.Prime) ∧ ∀ r < p, ¬(b + 2 ≤ r ∧ r.Prime) :=
    ⟨_, Nat.find_spec hex, fun _ => Nat.find_min hex⟩
  have hpGap : b + q + 1 < p := by
    by_contra! h
    have h2 := (Nat.dvd_add_right (hb (p - b) (by omega) (by omega))).2 dvd_rfl
    rw [Nat.add_sub_cancel' (by omega)] at h2
    have := hpPrime.eq_one_or_self_of_dvd _ h2
    omega
  have mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h := mono.add_le_nat (p - 1) 0
  rw [Nat.add_zero, Nat.nth_prime_zero_eq_two] at h
  refine ⟨nthPrime p - q, Nat.Odd.sub_odd ((Nat.nth_mem_of_infinite
    Nat.infinite_setOfPred_prime (p - 1)).odd_of_ne_two (by omega : 2 < Nat.nth Nat.Prime (p - 1)).ne') hqOdd,
    _, hpPrime, by unfold nthPrime; omega, by unfold nthPrime; omega, hq, fun r hr hrp ⟨h', _⟩ => ?_⟩
  have : r < b + 2 := not_le.1 fun h => hmin r hrp ⟨h, hr⟩
  have := hr.two_le
  have := mono.add_le_nat q (r - 1)
  have := mono.monotone (by omega : q + (r - 1) ≤ p - 1)
  unfold nthPrime at *
  omega
