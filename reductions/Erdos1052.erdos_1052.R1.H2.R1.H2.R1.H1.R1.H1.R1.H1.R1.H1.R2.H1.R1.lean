import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2
import Mathlib.Data.Nat.EvenOddRec
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

namespace Erdos1052ThickCase

private theorem castBinaryPower (m b e : ℕ) (hm : 1 < m) :
    ((Nat.evenOddRec 1 (fun _ (r : ℕ) => r * r % m)
      (fun _ r => r * r * b % m) e : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  induction e using Nat.evenOddRec with
  | h0 => simp
  | h_even k ih =>
    rw [Nat.evenOddRec_even _ _ _ (by simpa using Nat.mod_eq_of_lt hm)]
    simp only [ZMod.natCast_mod, Nat.cast_mul, ih, two_mul, pow_add]
  | h_odd k ih =>
    rw [Nat.evenOddRec_odd _ _ _ (by simpa using Nat.mod_eq_of_lt hm)]
    simp only [ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ, two_mul, pow_add]

private theorem binaryResidue {m b e r : ℕ} (hm : 1 < m)
    (h : Nat.evenOddRec 1 (fun _ (t : ℕ) => t * t % m)
      (fun _ t => t * t * b % m) e = r) :
    (b : ZMod m) ^ e = (r : ZMod m) := by
  rw [← castBinaryPower m b e hm, h]

private theorem prime65537 : Nat.Prime 65537 := by
  apply lucas_primality 65537 (3 : ZMod 65537)
  · exact binaryResidue (b := 3) (e := 65536) (r := 1) (by decide) (by decide +kernel)
  · intro q hq hd
    have h : 65537 - 1 = 2 ^ 16 := by decide
    rw [h] at hd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)
    change ((3 : ℕ) : ZMod 65537) ^ 32768 ≠ 1
    rw [binaryResidue (m := 65537) (b := 3) (e := 32768) (r := 65536)
      (by decide) (by decide +kernel)]
    decide +kernel

private theorem prime414721 : Nat.Prime 414721 := by
  apply lucas_primality 414721 (13 : ZMod 414721)
  · exact binaryResidue (b := 13) (e := 414720) (r := 1) (by decide) (by decide +kernel)
  · intro q hq hd
    have h : 414721 - 1 = 2 ^ 10 * 3 ^ 4 * 5 := by decide
    rw [h] at hd
    have possible : q = 2 ∨ q = 3 ∨ q = 5 := by
      rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hd)))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd))
    rcases possible with rfl | rfl | rfl
    · change ((13 : ℕ) : ZMod 414721) ^ 207360 ≠ 1
      rw [binaryResidue (m := 414721) (b := 13) (e := 207360) (r := 414720)
        (by decide) (by decide +kernel)]
      decide +kernel
    · change ((13 : ℕ) : ZMod 414721) ^ 138240 ≠ 1
      rw [binaryResidue (m := 414721) (b := 13) (e := 138240) (r := 114624)
        (by decide) (by decide +kernel)]
      decide +kernel
    · change ((13 : ℕ) : ZMod 414721) ^ 82944 ≠ 1
      rw [binaryResidue (m := 414721) (b := 13) (e := 82944) (r := 278647)
        (by decide) (by decide +kernel)]
      decide +kernel

private theorem prime6096383 : Nat.Prime 6096383 := by
  apply lucas_primality 6096383 (5 : ZMod 6096383)
  · exact binaryResidue (b := 5) (e := 6096382) (r := 1) (by decide) (by decide +kernel)
  · intro q hq hd
    have h : 6096383 - 1 = 2 * 179 * 17029 := by decide
    rw [h] at hd
    have possible : q = 2 ∨ q = 179 ∨ q = 17029 := by
      rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd))
    rcases possible with rfl | rfl | rfl
    · change ((5 : ℕ) : ZMod 6096383) ^ 3048191 ≠ 1
      rw [binaryResidue (m := 6096383) (b := 5) (e := 3048191) (r := 6096382)
        (by decide) (by decide +kernel)]
      decide +kernel
    · change ((5 : ℕ) : ZMod 6096383) ^ 34058 ≠ 1
      rw [binaryResidue (m := 6096383) (b := 5) (e := 34058) (r := 47568)
        (by decide) (by decide +kernel)]
      decide +kernel
    · change ((5 : ℕ) : ZMod 6096383) ^ 358 ≠ 1
      rw [binaryResidue (m := 6096383) (b := 5) (e := 358) (r := 1673662)
        (by decide) (by decide +kernel)]
      decide +kernel

private theorem prime44479210368001 : Nat.Prime 44479210368001 := by
  apply lucas_primality 44479210368001 (13 : ZMod 44479210368001)
  · exact binaryResidue (b := 13) (e := 44479210368000) (r := 1) (by decide) (by decide +kernel)
  · intro q hq hd
    have h : 44479210368001 - 1 = 2 ^ 10 * 3 * 5 ^ 3 * 19 * 6096383 := by decide
    rw [h] at hd
    have possible : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 19 ∨ q = 6096383 := by
      have dq {p : ℕ} (hp : p.Prime) (h : q ∣ p) : q = p :=
        (Nat.prime_dvd_prime_iff_eq hq hp).mp h
      rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · rcases hq.dvd_mul.mp hd with hd | hd
          · rcases hq.dvd_mul.mp hd with hd | hd
            · exact Or.inl (dq Nat.prime_two (hq.dvd_of_dvd_pow hd))
            · exact Or.inr (Or.inl (dq Nat.prime_three hd))
          · exact Or.inr (Or.inr (Or.inl (dq (by norm_num) (hq.dvd_of_dvd_pow hd))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (dq (by norm_num) hd))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (dq prime6096383 hd))))
    rcases possible with rfl | rfl | rfl | rfl | rfl
    · change ((13 : ℕ) : ZMod 44479210368001) ^ 22239605184000 ≠ 1
      rw [binaryResidue (m := 44479210368001) (b := 13) (e := 22239605184000) (r := 44479210368000)
        (by decide) (by decide +kernel)]
      decide +kernel
    · change ((13 : ℕ) : ZMod 44479210368001) ^ 14826403456000 ≠ 1
      rw [binaryResidue (m := 44479210368001) (b := 13) (e := 14826403456000) (r := 29675938452837)
        (by decide) (by decide +kernel)]
      decide +kernel
    · change ((13 : ℕ) : ZMod 44479210368001) ^ 8895842073600 ≠ 1
      rw [binaryResidue (m := 44479210368001) (b := 13) (e := 8895842073600) (r := 29879495865351)
        (by decide) (by decide +kernel)]
      decide +kernel
    · change ((13 : ℕ) : ZMod 44479210368001) ^ 2341011072000 ≠ 1
      rw [binaryResidue (m := 44479210368001) (b := 13) (e := 2341011072000) (r := 39983607103527)
        (by decide) (by decide +kernel)]
      decide +kernel
    · change ((13 : ℕ) : ZMod 44479210368001) ^ 7296000 ≠ 1
      rw [binaryResidue (m := 44479210368001) (b := 13) (e := 7296000) (r := 24431302149507)
        (by decide) (by decide +kernel)]
      decide +kernel

open scoped BigOperators

private theorem primeDvdOfSuccessor {n p q : ℕ} (hn : n ≠ 0)
    (balance : (∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t)) = 2 * n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (hq2 : ¬ q ∣ 2)
    (hs : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
  have hd := hs.trans (Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hmem)
  rw [balance] at hd
  exact (hq.dvd_mul.mp hd).resolve_left hq2

private theorem thickCaseForcesFourth {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (balance : (∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t)) = 2 * n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmod : n.factorization 2 % 32 = 16) (hfive : 5 ∣ n.factorization 2)
    (h61 : ¬ 61 ∣ n) (h65537 : 65537 ^ 2 ∣ n) (h414721 : 414721 ^ 2 ∣ n)
    (thick : (5001 / 5000 : ℚ) < ∏ p ∈ S, (1 + 5 / (p : ℚ))) :
    44479210368001 ^ 2 ∣ n ∧ 4 ≤ S.card := by
  have hmod5 : n.factorization 2 % 5 = 0 := Nat.mod_eq_zero_of_dvd hfive
  have hpower : n.factorization 2 = 80 * (2 * (n.factorization 2 / 160) + 1) := by omega
  have h80 : 2 ^ 80 + 1 ∣ 1 + (2 : ℕ) ^ n.factorization 2 := by
    rw [hpower, pow_mul]
    have hodd : Odd (2 * (n.factorization 2 / 160) + 1) := ⟨_, rfl⟩
    simpa only [add_comm, one_pow] using hodd.nat_add_dvd_pow_add_pow (2 ^ 80) 1
  have htwoFact : 1 ≤ n.factorization 2 := calc
    1 ≤ 16 := by decide
    _ = n.factorization 2 % 32 := hmod.symm
    _ ≤ n.factorization 2 := Nat.mod_le _ _
  have htwo : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn).mpr htwoFact
  have hlargePrime := prime44479210368001
  have factor : 44479210368001 ∣ (2 ^ 80 + 1 : ℕ) := ⟨27179570177, by norm_num⟩
  have hlarge : 44479210368001 ∣ n := primeDvdOfSuccessor hn balance Nat.prime_two htwo
    hlargePrime (Nat.not_dvd_of_pos_of_lt (by decide) (by decide)) (factor.trans h80)
  have hlargeFact : 1 ≤ n.factorization 44479210368001 :=
    (hlargePrime.dvd_iff_one_le_factorization hn).mp hlarge
  have hlargeSquare : 44479210368001 ^ 2 ∣ n := by
    apply (hlargePrime.pow_dvd_iff_le_factorization hn).mpr
    by_contra tooSmall
    have he : n.factorization 44479210368001 = 1 :=
      Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge tooSmall)) hlargeFact
    apply h61
    have successor : 61 ∣ 1 + 44479210368001 ^ n.factorization 44479210368001 := by
      rw [he, pow_one]
      exact ⟨729167383082, by norm_num⟩
    exact primeDvdOfSuccessor hn balance hlargePrime hlarge (by norm_num : Nat.Prime 61)
      (Nat.not_dvd_of_pos_of_lt (by decide) (by decide)) successor
  refine ⟨hlargeSquare, ?_⟩
  let forced : Finset ℕ := {65537, 414721, 44479210368001}
  have hforced : forced ⊆ S := by
    intro p hp
    simp only [forced, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (hS _).2 ⟨prime65537, by decide, h65537⟩
    · exact (hS _).2 ⟨prime414721, by decide, h414721⟩
    · exact (hS _).2 ⟨hlargePrime, by decide, hlargeSquare⟩
  have hcard : forced.card = 3 := by decide
  by_contra small
  have hcardLe : S.card ≤ forced.card := by
    rw [hcard]
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge small)
  have hfS := Finset.eq_of_subset_of_card_le hforced hcardLe
  rw [← hfS] at thick
  have tooLow : (∏ p ∈ forced, (1 + 5 / (p : ℚ))) ≤ 5001 / 5000 := by
    change (∏ p ∈ ({65537, 414721, 44479210368001} : Finset ℕ), (1 + 5 / (p : ℚ))) ≤ _
    rw [Finset.prod_insert (by decide : 65537 ∉ ({414721, 44479210368001} : Finset ℕ)),
      Finset.prod_pair (by decide : (414721 : ℕ) ≠ 44479210368001)]
    norm_num
  exact (not_lt_of_ge tooLow) thick

end Erdos1052ThickCase

-- Credit: @CelestiaDominance
-- The third factor of 2^80+1 is forced to occur with exponent at least two.
-- The three forced primes cannot reach the prescribed product on their own.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    n.factorization 65537 % 32 = 16 →
    5 ∣ padicValNat 2 n → 414721 ^ 2 ∣ n → 44479210368001 ^ 2 ∣ n → 4 ≤ S.card →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    128 ∣ n.factorization 65537 →
    5 ∣ padicValNat 2 n → 414721 ^ 2 ∣ n → 44479210368001 ^ 2 ∣ n → 4 ≤ S.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro stage16 stage128
  obtain ⟨A16, bound16⟩ := stage16
  obtain ⟨A128, bound128⟩ := stage128
  refine ⟨max A16 A128, ?_⟩
  intro n hu hsquare S hS hadm1 hadm2 h4 h3 hn5 h7 h19 hres h16 hn32 h31
    hsmall h223 h607 h48 hthick htwo ha16 h65537 ha3 ha7 h65537Key residue ha5 h414721 _
  have he2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hno61 : ¬ (61 : ℕ) ∣ n := by
    intro h61
    have impossible := hsmall 61 (by norm_num) h61 (by decide)
    norm_num at impossible
  obtain ⟨hcofactor, hfour⟩ := Erdos1052ThickCase.thickCaseForcesFourth hu.2.ne'
    (prod_eq_two_mul hu) hS (by simpa only [he2] using ha16) (by simpa only [he2] using ha5)
    hno61 h65537 h414721 hthick
  rcases residue with h16case | h128case
  · exact (bound16 n hu hsquare S hS hadm1 hadm2 h4 h3 hn5 h7 h19 hres h16 hn32 h31
      hsmall h223 h607 h48 hthick htwo ha16 h65537 ha3 ha7 h65537Key h16case ha5
      h414721 hcofactor hfour).trans (Nat.le_max_left _ _)
  · exact (bound128 n hu hsquare S hS hadm1 hadm2 h4 h3 hn5 h7 h19 hres h16 hn32 h31
      hsmall h223 h607 h48 hthick htwo ha16 h65537 ha3 ha7 h65537Key h128case ha5
      h414721 hcofactor hfour).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1
