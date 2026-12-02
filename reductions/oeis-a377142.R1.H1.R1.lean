import OMAReductions.R_oeis_a377142_R1
import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Nat.Totient

-- Credit: @The-Little-Bee
namespace OMA.R_oeis_a377142_R1_H1_R1

open OMA.S_oeis_a377142

/-- The totient equation forces the odd neighbour of twice a term to be
a power of a prime congruent to three modulo four. -/
def H1 : Prop :=
  ∀ m : ℕ, T m → ∃ r e : ℕ, r.Prime ∧ r % 4 = 3 ∧ 0 < e ∧ 2 * m - 1 = r ^ e

/-- The remaining arithmetic case has exponent at least three for the neighbour.
The displayed equation evaluates its totient explicitly. -/
def H2 : Prop :=
  ∀ m r e : ℕ, r.Prime → r % 4 = 3 → 3 ≤ e → 2 * m - 1 = r ^ e →
    r ^ (e - 1) * (r - 1) + 2 = 2 * (2 * m).totient →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p ^ (q - 1)

/-- When the neighbour is prime, the odd part of m must be one. -/
theorem prime_neighbour {m : ℕ} (hm : T m) (hp : (2 * m - 1).Prime) :
    ∃ q : ℕ, q.Prime ∧ m = 2 ^ (q - 1) := by
  obtain ⟨hmpos, heq⟩ := hm
  rw [Nat.totient_prime hp] at heq
  have hphi : (2 * m).totient = m := by omega
  obtain ⟨k, b, hodd, hmb⟩ := Nat.exists_eq_two_pow_mul_odd hmpos.ne'
  have hcop : (2 ^ (k + 1)).Coprime b :=
    (Nat.coprime_two_left.mpr hodd).pow_left _
  have hdouble : 2 * m = 2 ^ (k + 1) * b := by rw [hmb, pow_succ', mul_assoc]
  rw [hdouble, Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_two,
    hmb] at hphi
  have hbphi : b.totient = b := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) k)
    simpa using hphi
  have hb : b = 1 := by
    have hbpos : 0 < b := by obtain ⟨u, hu⟩ := hodd; omega
    by_contra h
    exact (Nat.totient_lt b (by omega)).ne hbphi
  have hm2 : m = 2 ^ k := by simpa [hb] using hmb
  have hmersenne : (2 ^ (k + 1) - 1).Prime := by
    simpa only [hm2, pow_succ'] using hp
  have hnotone : k + 1 ≠ 1 := by
    rintro h
    rw [h] at hmersenne
    exact Nat.not_prime_one (by simpa only [pow_one] using hmersenne)
  exact ⟨k + 1, (Nat.prime_of_pow_sub_one_prime hnotone hmersenne).2, by simpa using hm2⟩

/-- The divisors of a proper divisor b already account for b in the sum of
the totients of the divisors of m. The term at m is additional. -/
private theorem totient_add_divisor_le {m b : ℕ} (hm : 0 < m) (hd : b ∣ m) (hlt : b < m) :
    m.totient + b ≤ m := by
  have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hd hm
  have hnot : m ∉ b.divisors := fun h =>
    hlt.not_ge (Nat.le_of_dvd hbpos (Nat.dvd_of_mem_divisors h))
  have sub : insert m b.divisors ⊆ m.divisors := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hib
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hib).trans hd, hm.ne'⟩
  have bound : (insert m b.divisors).sum Nat.totient ≤ m.divisors.sum Nat.totient :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  simpa only [Finset.sum_insert hnot, Nat.sum_totient] using bound

/-- A square neighbour forces m to be prime: otherwise its largest proper
divisor would already exceed the whole deficit m - φ(m). -/
theorem square_neighbour {m r : ℕ} (hm : T m) (hr : r.Prime) (hmod : r % 4 = 3)
    (hsquare : 2 * m - 1 = r ^ 2) : m = 5 := by
  obtain ⟨hmpos, heq⟩ := hm
  have doubled : 2 * m = r ^ 2 + 1 := by omega
  have modd : Odd m := by
    obtain ⟨u, hru⟩ : ∃ u : ℕ, r = 4 * u + 3 := ⟨r / 4, by omega⟩
    rw [hru] at doubled
    exact ⟨4 * u ^ 2 + 6 * u + 2, by nlinarith⟩
  rw [hsquare, Nat.totient_prime_pow_succ hr 1, pow_one, Nat.totient_two_mul_of_odd modd] at heq
  have rid : r * (r - 1) + r = r ^ 2 := by
    calc
      r * (r - 1) + r = r * ((r - 1) + 1) := by ring
      _ = r ^ 2 := by rw [Nat.sub_add_cancel hr.one_le, pow_two]
  have deficit : 2 * m + 1 = 2 * m.totient + r := by omega
  have hm2 : 1 < m := by nlinarith [Nat.pow_le_pow_left (by omega : 3 ≤ r) 2]
  have mprime : m.Prime := by
    by_contra h
    let a := m.minFac
    let b := m / a
    have ha : 1 < a := (Nat.minFac_prime hm2.ne').one_lt
    have hab : a * b = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hbd : b ∣ m := ⟨a, hab.symm.trans (Nat.mul_comm a b)⟩
    have hblt : b < m := Nat.div_lt_self hmpos ha
    have hbound := totient_add_divisor_le hmpos hbd hblt
    have hsmall : 2 * b < r := by omega
    have habLe : a ≤ b := by
      have hs : a * a ≤ a * b := by
        calc
          a * a = a ^ 2 := (pow_two a).symm
          _ ≤ m := Nat.minFac_sq_le_self hmpos h
          _ = a * b := hab.symm
      exact Nat.le_of_mul_le_mul_left hs (by omega)
    have mLe : m ≤ b ^ 2 := by
      calc
        m = a * b := hab.symm
        _ ≤ b * b := Nat.mul_le_mul_right b habLe
        _ = b ^ 2 := (pow_two b).symm
    nlinarith [Nat.pow_le_pow_left hsmall.le 2]
  rw [Nat.totient_prime mprime] at deficit
  have : r = 3 := by omega
  subst r
  norm_num at doubled
  omega

theorem main : H1 → H2 → OMA.R_oeis_a377142_R1.H1 := by
  intro structureBound proper m hm
  obtain ⟨r, e, hr, hmod, he, hn⟩ := structureBound m hm
  by_cases h : e = 1
  · have hnprime : (2 * m - 1).Prime := by simpa [hn, h] using hr
    obtain ⟨q, hq, hm2⟩ := prime_neighbour hm hnprime
    exact ⟨2, q, Nat.prime_two, hq, hm2⟩
  · by_cases hs : e = 2
    · have hm5 := square_neighbour hm hr hmod (by simpa [hs] using hn)
      exact ⟨5, 2, by decide, by decide, by simpa using hm5⟩
    · apply proper m r e hr hmod (by omega) hn
      rw [← Nat.totient_prime_pow hr he, ← hn]
      exact hm.2

end OMA.R_oeis_a377142_R1_H1_R1
