import OMAStatements.S_mo_108612
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_108612.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (Set.finite_singleton 0).subset ?_
    intro x hx
    simpa [Nat.totient_eq_zero] using hx
  · refine ((Nat.factorial (n+1))^(n+1)).divisors.finite_toSet.subset ?_
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
      omega
    have hf0 : (Nat.factorial (n+1))^(n+1) ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero _)
    simp only [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, hf0⟩
    rw [← Nat.factorization_prime_le_iff_dvd hx0 hf0]
    intro p hp
    rcases Nat.eq_zero_or_pos (x.factorization p) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · have hdvd : p ^ (x.factorization p) ∣ x := Nat.ordProj_dvd x p
      have h1 : Nat.totient (p ^ (x.factorization p)) ∣ n := hx ▸ Nat.totient_dvd_of_dvd hdvd
      rw [Nat.totient_prime_pow hp hpos] at h1
      have hp1 : p - 1 ≤ n := Nat.le_of_dvd hn (dvd_trans (dvd_mul_left _ _) h1)
      have hp2 : p ^ (x.factorization p - 1) ≤ n :=
        Nat.le_of_dvd hn (dvd_trans (dvd_mul_right _ _) h1)
      have he1 : x.factorization p - 1 < n := lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) hp2
      have hpd : p ∣ (n+1).factorial := (hp.dvd_factorial).2 (by omega)
      have h3 : p ^ (n+1) ∣ (n+1).factorial ^ (n+1) := pow_dvd_pow_of_dvd hpd _
      have h4 := (hp.pow_dvd_iff_le_factorization hf0).1 h3
      omega
