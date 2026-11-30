import OMAStatements.S_oeis_a245569

/-!
# Reduction of OEIS A245569 via Kummer's theorem and low-digit base-3, base-5, base-7 sieving

`OMA.S_oeis_a245569.main` asserts that `{n : ℕ | Squarefree (Nat.choose (2 ^ n - 1) n)}` is finite.

By Kummer's theorem (`padicValNat_choose`), for any prime `p` and `n ≥ 1`, the `p`-adic valuation
of `Nat.choose (2 ^ n - 1) n` counts the positive exponents `i` with a borrow in base `p` when
subtracting `n` from `2 ^ n - 1`, i.e. `(2 ^ n - 1) % p ^ i < n % p ^ i`. Thus two distinct
positive exponents `i < j` with borrows force `p ^ 2 ∣ Nat.choose (2 ^ n - 1) n`, ruling out
`IsTerm n`.

Because `2 ^ n - 1 (mod p ^ k)` is periodic in `n`, checking the lowest digits in bases `3`
(mod `27`, period `54`, eliminating `24/54`), `5` (mod `25`, period `100`, eliminating `27/100`),
and `7` (mod `49`, period `147`, eliminating `48/147`) rules out `98586 / 132300` (~74.5%) of all
natural numbers unconditionally. This reduces the conjecture to establishing two Kummer borrows
for all sufficiently large surviving even (`H1`) and odd (`H2`) integers.
-/

-- Credit: @leandromusser

namespace OMA.R_oeis_a245569_R1

private lemma carry_of_mod_lt {m k q : ℕ} (hkm : k ≤ m) (hlt : m % q < k % q) :
    q ≤ k % q + (m - k) % q := by
  by_contra h
  have hltq : k % q + (m - k) % q < q := by omega
  have hm : m = q * (k / q + (m - k) / q) + (k % q + (m - k) % q) := by
    have hk := Nat.div_add_mod k q
    have hd := Nat.div_add_mod (m - k) q
    rw [mul_add]
    omega
  have hmod : m % q = k % q + (m - k) % q := by
    conv_lhs => rw [hm]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hltq]
  omega

private lemma not_isTerm_of_two_borrows {n p i j : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hi : 1 ≤ i) (hij : i < j)
    (hbi : (2 ^ n - 1) % p ^ i < n % p ^ i)
    (hbj : (2 ^ n - 1) % p ^ j < n % p ^ j) :
    ¬ OMA.S_oeis_a245569.IsTerm n := by
  have : Fact p.Prime := ⟨hp⟩
  have hle : n ≤ 2 ^ n - 1 := by
    have hlt := Nat.lt_two_pow_self (n := n)
    omega
  let b := max (Nat.log p (2 ^ n - 1) + 1) (j + 1)
  have hnb : Nat.log p (2 ^ n - 1) < b := by omega
  have hval := padicValNat_choose (p := p) hle hnb
  have hsub : ({i, j} : Finset ℕ) ⊆
      (Finset.Ico 1 b).filter (fun e => p ^ e ≤ n % p ^ e + (2 ^ n - 1 - n) % p ^ e) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [Finset.mem_filter, Finset.mem_Ico]
    rcases he with rfl | rfl
    · exact ⟨⟨hi, by omega⟩, carry_of_mod_lt hle hbi⟩
    · exact ⟨⟨by omega, by omega⟩, carry_of_mod_lt hle hbj⟩
  have hcard : 2 ≤ padicValNat p (Nat.choose (2 ^ n - 1) n) := by
    rw [hval]
    exact (Finset.card_pair (by omega : i ≠ j)).symm.le.trans (Finset.card_le_card hsub)
  have hne : Nat.choose (2 ^ n - 1) n ≠ 0 := Nat.choose_ne_zero hle
  have hdvd : p ^ 2 ∣ Nat.choose (2 ^ n - 1) n :=
    (padicValNat_dvd_iff_le hne).mpr hcard
  intro hsq
  have hunit : IsUnit p := hsq p (by simpa [pow_two] using hdvd)
  exact hp.ne_one (Nat.isUnit_iff.mp hunit)

private lemma two_pow_mod_periodic {q T : ℕ} (hq1 : 1 < q) (hper : 2 ^ T % q = 1) (n : ℕ) :
    2 ^ n % q = 2 ^ (n % T) % q := by
  have hdecomp : n = T * (n / T) + n % T := (Nat.div_add_mod n T).symm
  conv_lhs => rw [hdecomp, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hper, one_pow]
  rw [Nat.mod_eq_of_lt hq1, one_mul, Nat.mod_mod]

private lemma two_pow_sub_one_mod {q T : ℕ} (hqodd : q % 2 = 1) (hq1 : 1 < q)
    (hper : 2 ^ T % q = 1) (n : ℕ) :
    (2 ^ n - 1) % q = (2 ^ (n % T) - 1) % q := by
  have hcop : Nat.Coprime 2 q := (Nat.coprime_two_left).mpr (Nat.odd_iff.mpr hqodd)
  have hnz : ∀ m : ℕ, 2 ^ m % q ≠ 0 := by
    intro m hm
    have hd : q ∣ 2 ^ m := Nat.dvd_of_mod_eq_zero hm
    have hq_unit : q ∣ 1 := (hcop.pow_left m).symm.dvd_of_dvd_mul_left (by simpa using hd)
    have : q ≤ 1 := Nat.le_of_dvd Nat.one_pos hq_unit
    omega
  have hsub : ∀ m : ℕ, (2 ^ m - 1) % q = 2 ^ m % q - 1 := by
    intro m
    have h1 : 1 ≤ 2 ^ m % q := Nat.pos_of_ne_zero (hnz m)
    have hlt : 2 ^ m % q < q := Nat.mod_lt _ (by omega)
    have hdiv := Nat.div_add_mod (2 ^ m) q
    have heq : 2 ^ m - 1 = q * (2 ^ m / q) + (2 ^ m % q - 1) := by omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hsub n, hsub (n % T), two_pow_mod_periodic hq1 hper n]

private lemma elim_mod_54 {n : ℕ} (hn : 1 ≤ n)
    (hmem : n % 54 ∈ ([5, 8, 13, 14, 16, 17, 20, 22, 23, 24, 25, 26,
      32, 34, 35, 38, 41, 42, 44, 48, 49, 50, 52, 53] : List ℕ)) :
    ¬ OMA.S_oeis_a245569.IsTerm n := by
  have hcheck : ∀ r ∈ ([5, 8, 13, 14, 16, 17, 20, 22, 23, 24, 25, 26,
      32, 34, 35, 38, 41, 42, 44, 48, 49, 50, 52, 53] : List ℕ),
      ((2 ^ (r % 18) - 1) % 3 < r % 3 ∧ (2 ^ (r % 18) - 1) % 9 < r % 9) ∨
      ((2 ^ (r % 18) - 1) % 3 < r % 3 ∧ (2 ^ (r % 18) - 1) % 27 < r % 27) ∨
      ((2 ^ (r % 18) - 1) % 9 < r % 9 ∧ (2 ^ (r % 18) - 1) % 27 < r % 27) := by decide
  have hmod18 : n % 54 % 18 = n % 18 := Nat.mod_mod_of_dvd n ⟨3, by decide⟩
  have h3 : (2 ^ n - 1) % 3 = (2 ^ (n % 54 % 18) - 1) % 3 := by
    rw [hmod18]; exact two_pow_sub_one_mod (by decide) (by decide) (by decide) n
  have h9 : (2 ^ n - 1) % 9 = (2 ^ (n % 54 % 18) - 1) % 9 := by
    rw [hmod18]; exact two_pow_sub_one_mod (by decide) (by decide) (by decide) n
  have h27 : (2 ^ n - 1) % 27 = (2 ^ (n % 54 % 18) - 1) % 27 := by
    rw [hmod18]; exact two_pow_sub_one_mod (by decide) (by decide) (by decide) n
  have hn3 : n % 3 = n % 54 % 3 := (Nat.mod_mod_of_dvd n ⟨18, by decide⟩).symm
  have hn9 : n % 9 = n % 54 % 9 := (Nat.mod_mod_of_dvd n ⟨6, by decide⟩).symm
  have hn27 : n % 27 = n % 54 % 27 := (Nat.mod_mod_of_dvd n ⟨2, by decide⟩).symm
  rcases hcheck (n % 54) hmem with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact not_isTerm_of_two_borrows (i := 1) (j := 2) hn (by decide : Nat.Prime 3)
      (by decide) (by decide) (by rw [pow_one, h3, hn3]; exact a) (by rw [show 3 ^ 2 = 9 by decide, h9, hn9]; exact b)
  · exact not_isTerm_of_two_borrows (i := 1) (j := 3) hn (by decide : Nat.Prime 3)
      (by decide) (by decide) (by rw [pow_one, h3, hn3]; exact a) (by rw [show 3 ^ 3 = 27 by decide, h27, hn27]; exact b)
  · exact not_isTerm_of_two_borrows (i := 2) (j := 3) hn (by decide : Nat.Prime 3)
      (by decide) (by decide) (by rw [show 3 ^ 2 = 9 by decide, h9, hn9]; exact a) (by rw [show 3 ^ 3 = 27 by decide, h27, hn27]; exact b)

private lemma elim_mod_100 {n : ℕ} (hn : 1 ≤ n)
    (hmem : n % 100 ∈ ([8, 14, 16, 19, 23, 24, 34, 36, 39, 43, 44, 48, 49,
      63, 68, 69, 72, 73, 74, 83, 88, 89, 93, 94, 96, 97, 99] : List ℕ)) :
    ¬ OMA.S_oeis_a245569.IsTerm n := by
  have hcheck : ∀ r ∈ ([8, 14, 16, 19, 23, 24, 34, 36, 39, 43, 44, 48, 49,
      63, 68, 69, 72, 73, 74, 83, 88, 89, 93, 94, 96, 97, 99] : List ℕ),
      (2 ^ (r % 20) - 1) % 5 < r % 5 ∧ (2 ^ (r % 20) - 1) % 25 < r % 25 := by decide
  have hmod20 : n % 100 % 20 = n % 20 := Nat.mod_mod_of_dvd n ⟨5, by decide⟩
  have h5 : (2 ^ n - 1) % 5 = (2 ^ (n % 100 % 20) - 1) % 5 := by
    rw [hmod20]; exact two_pow_sub_one_mod (by decide) (by decide) (by decide) n
  have h25 : (2 ^ n - 1) % 25 = (2 ^ (n % 100 % 20) - 1) % 25 := by
    rw [hmod20]; exact two_pow_sub_one_mod (by decide) (by decide) (by decide) n
  have hn5 : n % 5 = n % 100 % 5 := (Nat.mod_mod_of_dvd n ⟨20, by decide⟩).symm
  have hn25 : n % 25 = n % 100 % 25 := (Nat.mod_mod_of_dvd n ⟨4, by decide⟩).symm
  obtain ⟨a, b⟩ := hcheck (n % 100) hmem
  exact not_isTerm_of_two_borrows (i := 1) (j := 2) hn (by decide : Nat.Prime 5)
    (by decide) (by decide) (by rw [pow_one, h5, hn5]; exact a) (by rw [show 5 ^ 2 = 25 by decide, h25, hn25]; exact b)

private lemma elim_mod_147 {n : ℕ} (hn : 1 ≤ n)
    (hmem : n % 147 ∈ ([13, 24, 25, 27, 30, 33, 34, 36, 37, 40, 41, 45, 46, 47, 48,
      66, 67, 69, 72, 76, 79, 83, 87, 88, 89, 90, 93, 94, 95, 96, 97, 108,
      118, 121, 125, 129, 130, 131, 132, 135, 137, 138, 139, 141, 142, 144, 145, 146] : List ℕ)) :
    ¬ OMA.S_oeis_a245569.IsTerm n := by
  have hcheck : ∀ r ∈ ([13, 24, 25, 27, 30, 33, 34, 36, 37, 40, 41, 45, 46, 47, 48,
      66, 67, 69, 72, 76, 79, 83, 87, 88, 89, 90, 93, 94, 95, 96, 97, 108,
      118, 121, 125, 129, 130, 131, 132, 135, 137, 138, 139, 141, 142, 144, 145, 146] : List ℕ),
      (2 ^ (r % 21) - 1) % 7 < r % 7 ∧ (2 ^ (r % 21) - 1) % 49 < r % 49 := by decide
  have hmod21 : n % 147 % 21 = n % 21 := Nat.mod_mod_of_dvd n ⟨7, by decide⟩
  have h7 : (2 ^ n - 1) % 7 = (2 ^ (n % 147 % 21) - 1) % 7 := by
    rw [hmod21]; exact two_pow_sub_one_mod (by decide) (by decide) (by decide) n
  have h49 : (2 ^ n - 1) % 49 = (2 ^ (n % 147 % 21) - 1) % 49 := by
    rw [hmod21]; exact two_pow_sub_one_mod (by decide) (by decide) (by decide) n
  have hn7 : n % 7 = n % 147 % 7 := (Nat.mod_mod_of_dvd n ⟨21, by decide⟩).symm
  have hn49 : n % 49 = n % 147 % 49 := (Nat.mod_mod_of_dvd n ⟨3, by decide⟩).symm
  obtain ⟨a, b⟩ := hcheck (n % 147) hmem
  exact not_isTerm_of_two_borrows (i := 1) (j := 2) hn (by decide : Nat.Prime 7)
    (by decide) (by decide) (by rw [pow_one, h7, hn7]; exact a) (by rw [show 7 ^ 2 = 49 by decide, h49, hn49]; exact b)

/-- Surviving even integers eventually admit a prime with two distinct Kummer borrows. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    n % 54 ∉ ([5, 8, 13, 14, 16, 17, 20, 22, 23, 24, 25, 26,
      32, 34, 35, 38, 41, 42, 44, 48, 49, 50, 52, 53] : List ℕ) →
    n % 100 ∉ ([8, 14, 16, 19, 23, 24, 34, 36, 39, 43, 44, 48, 49,
      63, 68, 69, 72, 73, 74, 83, 88, 89, 93, 94, 96, 97, 99] : List ℕ) →
    n % 147 ∉ ([13, 24, 25, 27, 30, 33, 34, 36, 37, 40, 41, 45, 46, 47, 48,
      66, 67, 69, 72, 76, 79, 83, 87, 88, 89, 90, 93, 94, 95, 96, 97, 108,
      118, 121, 125, 129, 130, 131, 132, 135, 137, 138, 139, 141, 142, 144, 145, 146] : List ℕ) →
    ∃ p i j : ℕ, p.Prime ∧ 1 ≤ i ∧ i < j ∧
      (2 ^ n - 1) % p ^ i < n % p ^ i ∧ (2 ^ n - 1) % p ^ j < n % p ^ j

/-- Surviving odd integers eventually admit a prime with two distinct Kummer borrows. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
    n % 54 ∉ ([5, 8, 13, 14, 16, 17, 20, 22, 23, 24, 25, 26,
      32, 34, 35, 38, 41, 42, 44, 48, 49, 50, 52, 53] : List ℕ) →
    n % 100 ∉ ([8, 14, 16, 19, 23, 24, 34, 36, 39, 43, 44, 48, 49,
      63, 68, 69, 72, 73, 74, 83, 88, 89, 93, 94, 96, 97, 99] : List ℕ) →
    n % 147 ∉ ([13, 24, 25, 27, 30, 33, 34, 36, 37, 40, 41, 45, 46, 47, 48,
      66, 67, 69, 72, 76, 79, 83, 87, 88, 89, 90, 93, 94, 95, 96, 97, 108,
      118, 121, 125, 129, 130, 131, 132, 135, 137, 138, 139, 141, 142, 144, 145, 146] : List ℕ) →
    ∃ p i j : ℕ, p.Prime ∧ 1 ≤ i ∧ i < j ∧
      (2 ^ n - 1) % p ^ i < n % p ^ i ∧ (2 ^ n - 1) % p ^ j < n % p ^ j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245569.main := by
  rintro ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
  refine (Set.finite_lt_nat (max (max N₁ N₂) 1)).subset ?_
  intro n hn
  by_contra hge
  simp only [Set.mem_ofPred_eq, not_lt] at hge
  have h1 : 1 ≤ n := by omega
  have hN1 : N₁ ≤ n := by omega
  have hN2 : N₂ ≤ n := by omega
  by_cases h3 : n % 54 ∈ ([5, 8, 13, 14, 16, 17, 20, 22, 23, 24, 25, 26,
      32, 34, 35, 38, 41, 42, 44, 48, 49, 50, 52, 53] : List ℕ)
  · exact elim_mod_54 h1 h3 hn
  by_cases h5 : n % 100 ∈ ([8, 14, 16, 19, 23, 24, 34, 36, 39, 43, 44, 48, 49,
      63, 68, 69, 72, 73, 74, 83, 88, 89, 93, 94, 96, 97, 99] : List ℕ)
  · exact elim_mod_100 h1 h5 hn
  by_cases h7 : n % 147 ∈ ([13, 24, 25, 27, 30, 33, 34, 36, 37, 40, 41, 45, 46, 47, 48,
      66, 67, 69, 72, 76, 79, 83, 87, 88, 89, 90, 93, 94, 95, 96, 97, 108,
      118, 121, 125, 129, 130, 131, 132, 135, 137, 138, 139, 141, 142, 144, 145, 146] : List ℕ)
  · exact elim_mod_147 h1 h7 hn
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨p, i, j, hp, hi, hij, hbi, hbj⟩ := h₁ n hN1 he h3 h5 h7
    exact not_isTerm_of_two_borrows h1 hp hi hij hbi hbj hn
  · obtain ⟨p, i, j, hp, hi, hij, hbi, hbj⟩ := h₂ n hN2 ho h3 h5 h7
    exact not_isTerm_of_two_borrows h1 hp hi hij hbi hbj hn

end OMA.R_oeis_a245569_R1
