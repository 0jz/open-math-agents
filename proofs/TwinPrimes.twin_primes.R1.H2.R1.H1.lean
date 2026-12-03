import OMAReductions.R_TwinPrimes_twin_primes_R1_H2_R1

open Filter Finset Real
open scoped Topology BigOperators ArithmeticFunction.Moebius

namespace OMA.TPH1

lemma card_mod (p : ℕ) (hp : p.Prime) :
    ((({0, 2} : Finset ℕ).image (fun a => a % p)).card : ℝ) = if p = 2 then 1 else 2 := by
  split_ifs with h
  · subst h; simp [Finset.image_insert, Finset.image_singleton]
  · have h2 : 2 % p ≠ 0 := by
      intro h0
      have := Nat.dvd_of_mod_eq_zero h0
      exact h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    rw [Finset.image_insert, Finset.image_singleton, Nat.zero_mod,
      Finset.card_insert_of_notMem (by simpa [eq_comm] using h2)]
    simp

lemma even_term (N n : ℕ) (hN : 2 ≤ N) (hn : n ∈ Ioc N (2 * N)) (he : ¬ n % 2 = 1) (c : ℝ) :
    ((if n.Prime then log (n : ℝ) else 0) +
      (if (n + 2).Prime then log ((n + 2 : ℕ) : ℝ) else 0)) * c = 0 := by
  rw [Finset.mem_Ioc] at hn
  have h1 : ¬ n.Prime := by
    intro hp; rcases hp.eq_two_or_odd with h | h <;> omega
  have h2 : ¬ (n + 2).Prime := by
    intro hp; rcases hp.eq_two_or_odd with h | h <;> omega
  simp [h1, h2]

end OMA.TPH1

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R1_H2_R1.H1 := by
  rintro ⟨r, hr0, hr1, l, k, hl, hmain⟩
  refine ⟨r, hr0, hr1, l, hl, 1 / ((k : ℝ) + 1), by positivity, ?_⟩
  simp only at hmain ⊢
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨N, hN, hineq⟩ := hmain M
  refine ⟨N, le_trans (le_max_left _ _) hN, ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hS2 : (∏' p : Nat.Primes,
      (1 - ((({0, 2} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) /
        (1 - 1 / (p : ℝ)) ^ 2) = ∏' p : Nat.Primes,
      (1 - (if (p : ℕ) = 2 then (1 : ℝ) else 2) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2 := by
    congr 1; funext p; rw [OMA.TPH1.card_mod p p.2]
  have hprod : ∀ n : ℕ, (∏ a ∈ ({0, 2} : Finset ℕ), (n + a)) = n * (n + 2) := by
    intro n; rw [Finset.prod_insert (by decide), Finset.prod_singleton]; ring
  simp only [hprod, hS2]
  refine le_trans hineq (le_of_eq ?_)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn => ?_
  by_cases ho : n % 2 = 1
  · rw [if_pos ho]
  · rw [if_neg ho]; exact (OMA.TPH1.even_term N n hN2 hn ho _).symm
