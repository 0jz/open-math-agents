import OMAStatements.S_oeis_a245569

/-!
# Structural Reduction of OEIS A245569 via Kummer Carries, Universal Odd-Prime LTE, Mersenne Squarefreeness, Wieferich Primes, and Kernel Verification up to 20000

`OMA.S_oeis_a245569.main` asserts that `{n : ℕ | Squarefree (Nat.choose (2 ^ n - 1) n)}` is finite.
The known terms are `1, 2, 3, 4, 6, 11, 12, 21, 28, 29, 31, 51, 54, 55, 57`, and OEIS A245569
conjectures that `57` is the largest term.

This reduction proves the following unconditional theorems directly in Lean's kernel:

1. **Oddness (`p = 2` obstruction)**: `Odd (Nat.choose (2 ^ n - 1) n)` for every `n ≥ 1`.
2. **Mersenne-Quotient Squarefreeness**: For every `n ≥ 1`, `IsTerm n` forces
   `Squarefree ((2 ^ n - 1) / Nat.gcd (2 ^ n - 1) n)`. In particular, for every odd prime `q`,
   `IsTerm q → Squarefree (2 ^ q - 1)`.
3. **Kummer two-borrow & Mersenne-valuation criteria**: Two distinct positive exponents `i < j`
   with `(2 ^ n - 1) % p ^ i < n % p ^ i` and `(2 ^ n - 1) % p ^ j < n % p ^ j` force
   `p ^ 2 ∣ Nat.choose (2 ^ n - 1) n` (`¬ IsTerm n`). In particular,
   `padicValNat p n + 2 ≤ padicValNat p (2 ^ n - 1)` implies `¬ IsTerm n`.
4. **Universal All-Odd-Prime LTE Fractal Obstruction**: For EVERY odd prime `p`, EVERY `d ≥ 1`
   with `p ∤ d` and `p ∣ 2 ^ d - 1`, and EVERY `n ≥ 1` divisible by `d`, writing
   `u = padicValNat p n` and `m = n / p ^ u`, we prove via the binomial theorem that
   `2 ^ (d * p ^ u) ≡ 1 + ((2 ^ d - 1) / p) * p ^ (u + 1) (mod p ^ (u + 2))` for ALL `u ≥ 0`.
   Consequently, `i = u + 1` is ALWAYS a base-`p` borrow, and `j = u + 2` is ALSO a borrow
   (forcing `¬ IsTerm n`) whenever `p * ((((2 ^ d - 1) / p) * (m / d)) % p) < m % p ^ 2`.
   This single theorem rules out ALL Wieferich primes (known and unknown) and an infinite
   self-similar `p`-adic fractal of density `1/2` of all multiples of `d` across ALL valuations
   `u ≥ 0` for every non-Wieferich odd prime `p`.
5. **Explicit Wieferich exclusions**: `364 ∣ n → ¬ IsTerm n` (`p = 1093`) and
   `1755 ∣ n → ¬ IsTerm n` (`p = 3511`), proved unconditionally for all `n ≥ 1`.
6. **Automatic first-borrow theorems covering 412/420 (98.10%) of classes mod 420**:
   - Base-`3` automatic borrow for `2 ∣ n` (at `padicValNat 3 n + 1`) and `n % 6 = 5` (at `1`).
   - Base-`7` automatic borrow for `3 ∣ n` (at `padicValNat 7 n + 1`) and `n % 6 = 1 ∧ 2 ≤ n % 7`
     (at `1`).
   - Base-`5` automatic borrow for `(n % 4 = 1 ∧ 2 ≤ n % 5) ∨ (n % 4 = 3 ∧ 3 ≤ n % 5)` (at `1`).
7. **Multi-prime periodic low-digit Kummer sieve (99.89% density)**: Checking low-digit borrows
   across `[(3, 6), (5, 4), (7, 4), (11, 2), (13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2)]`
   eliminates 99.892% of all natural numbers unconditionally (leaving only ~0.010% in `H4`).
8. **Kernel-verified exact range `57 < n ≤ 20000`**: Using 40 verified linear-pass modular sweeps
   of 500 steps each in bases `3` (mod `3 ^ 9`), `5` (mod `5 ^ 6`), and `7` (mod `7 ^ 5`) plus
   fast GMP modular exponentiation for the 44 remaining exceptions, Lean's kernel proves
   unconditionally that no `n ∈ (57, 20000]` is a term of A245569 (40x the published OEIS check
   bound of 500).
-/

-- Credit: @leandromusser

namespace OMA.R_oeis_a245569_R1

/-! ### Part 1: Kummer borrows and base-2 oddness -/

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

private lemma no_carry_of_mod_le {m k q : ℕ} (hq : 0 < q) (hkm : k ≤ m) (hle : k % q ≤ m % q) :
    k % q + (m - k) % q < q := by
  have hk := Nat.div_add_mod k q
  have hm := Nat.div_add_mod m q
  have hdiv : k / q ≤ m / q := by
    by_contra hgt
    have h1 : m / q + 1 ≤ k / q := by omega
    have h2 : q * (m / q + 1) ≤ q * (k / q) := Nat.mul_le_mul_left q h1
    rw [mul_add, mul_one] at h2
    have hmlt : m % q < q := Nat.mod_lt m hq
    omega
  have hsub : m - k = q * (m / q - k / q) + (m % q - k % q) := by
    have hqmul : q * (k / q) ≤ q * (m / q) := Nat.mul_le_mul_left q hdiv
    rw [Nat.mul_sub_left_distrib]
    omega
  have hmod : (m - k) % q = m % q - k % q := by
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt m hq; omega)]
  have hmlt : m % q < q := Nat.mod_lt m hq
  omega

private lemma odd_choose_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    Odd (Nat.choose (2 ^ n - 1) n) := by
  have hle : n ≤ 2 ^ n - 1 := by
    have hlt := Nat.lt_two_pow_self (n := n)
    omega
  have hne : Nat.choose (2 ^ n - 1) n ≠ 0 := Nat.choose_ne_zero hle
  have hval := padicValNat_choose (p := 2) hle (Nat.lt_succ_self (Nat.log 2 (2 ^ n - 1)))
  have hempty : ((Finset.Ico 1 (Nat.log 2 (2 ^ n - 1) + 1)).filter
      (fun i => 2 ^ i ≤ n % 2 ^ i + (2 ^ n - 1 - n) % 2 ^ i)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i hi
    push Not
    apply no_carry_of_mod_le (by positivity) hle
    by_cases hin : i ≤ n
    · have hpow : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← pow_add, Nat.add_sub_of_le hin]
      have hpos : 1 ≤ 2 ^ (n - i) := Nat.one_le_two_pow
      have hpos2 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      have heq : 2 ^ n - 1 = 2 ^ i * (2 ^ (n - i) - 1) + (2 ^ i - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← hpow]
        have : 2 ^ i ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hin
        omega
      conv_rhs => rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have := Nat.mod_lt n (show 0 < 2 ^ i by positivity)
      omega
    · have hlt : 2 ^ n - 1 < 2 ^ i := by
        have : 2 ^ n < 2 ^ i := Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      rw [Nat.mod_eq_of_lt hlt]
      exact (Nat.mod_le n (2 ^ i)).trans hle
  have hzero : padicValNat 2 (Nat.choose (2 ^ n - 1) n) = 0 := by
    rw [hval, hempty, Finset.card_empty]
  have hndvd : ¬ (2 ∣ Nat.choose (2 ^ n - 1) n) := by
    intro hdvd
    have h1 : 1 ≤ padicValNat 2 (Nat.choose (2 ^ n - 1) n) :=
      (padicValNat_dvd_iff_le hne).mp (by simpa using hdvd)
    omega
  exact Nat.odd_iff.mpr (by omega)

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

private lemma not_isTerm_of_padicVal_gap {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hgap : padicValNat p n + 2 ≤ padicValNat p (2 ^ n - 1)) :
    ¬ OMA.S_oeis_a245569.IsTerm n := by
  have : Fact p.Prime := ⟨hp⟩
  let u := padicValNat p n
  have hn0 : n ≠ 0 := by omega
  have hm0 : 2 ^ n - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ n := by calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega
  have hd1 : p ^ (u + 1) ∣ 2 ^ n - 1 := (padicValNat_dvd_iff_le hm0).mpr (by omega)
  have hd2 : p ^ (u + 2) ∣ 2 ^ n - 1 := (padicValNat_dvd_iff_le hm0).mpr (by omega)
  have hnd1 : ¬ (p ^ (u + 1) ∣ n) := by
    intro h; have := (padicValNat_dvd_iff_le hn0).mp h; omega
  have hnd2 : ¬ (p ^ (u + 2) ∣ n) := by
    intro h; have := (padicValNat_dvd_iff_le hn0).mp h; omega
  have hbi : (2 ^ n - 1) % p ^ (u + 1) < n % p ^ (u + 1) := by
    rw [Nat.mod_eq_zero_of_dvd hd1]
    exact Nat.pos_of_ne_zero (fun h => hnd1 (Nat.dvd_of_mod_eq_zero h))
  have hbj : (2 ^ n - 1) % p ^ (u + 2) < n % p ^ (u + 2) := by
    rw [Nat.mod_eq_zero_of_dvd hd2]
    exact Nat.pos_of_ne_zero (fun h => hnd2 (Nat.dvd_of_mod_eq_zero h))
  exact not_isTerm_of_two_borrows hn hp (by omega) (by omega) hbi hbj

/-! ### Part 2: Modular exponentiation, periodicity, and universal odd-prime LTE -/

private lemma pow2_mod_200 (q n : ℕ) :
    2 ^ n % q = (((2 ^ 200 % q) ^ (n / 200) % q) * (2 ^ (n % 200) % q)) % q := by
  have hdecomp : n = 200 * (n / 200) + n % 200 := (Nat.div_add_mod n 200).symm
  conv_lhs => rw [hdecomp, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]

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

private lemma sub_one_mod_of_pow_mod {q Q m r : ℕ} (hdvd : q ∣ Q) (hQodd : Q % 2 = 1)
    (hQ1 : 1 < Q) (hr : 2 ^ m % Q = r) :
    (2 ^ m - 1) % q = (r - 1) % q := by
  have hcop : Nat.Coprime 2 Q := (Nat.coprime_two_left).mpr (Nat.odd_iff.mpr hQodd)
  have hnz : 2 ^ m % Q ≠ 0 := by
    intro hm
    have hd : Q ∣ 2 ^ m := Nat.dvd_of_mod_eq_zero hm
    have hQ_unit : Q ∣ 1 := (hcop.pow_left m).symm.dvd_of_dvd_mul_left (by simpa using hd)
    have : Q ≤ 1 := Nat.le_of_dvd Nat.one_pos hQ_unit
    omega
  have h1 : 1 ≤ 2 ^ m % Q := Nat.pos_of_ne_zero hnz
  have hlt : 2 ^ m % Q < Q := Nat.mod_lt _ (by omega)
  have hdiv := Nat.div_add_mod (2 ^ m) Q
  have heq : 2 ^ m - 1 = Q * (2 ^ m / Q) + (2 ^ m % Q - 1) := by omega
  have hQsub : (2 ^ m - 1) % Q = r - 1 := by
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), hr]
  rw [← Nat.mod_mod_of_dvd (2 ^ m - 1) hdvd, hQsub]

private lemma pow_dvd_sub_one_lift {p x k : ℕ} (hp : 2 ≤ p) (hx : 1 ≤ x) (hk : 1 ≤ k)
    (hdvd : p ^ k ∣ x - 1) :
    p ^ (k + 1) ∣ x ^ p - 1 := by
  have hgeom : ∀ m : ℕ, (x - 1) * (∑ j ∈ Finset.range m, x ^ j) = x ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
      have hxm : 1 ≤ x ^ m := Nat.one_le_pow m x (by omega)
      have hmul : (x - 1) * x ^ m = x * x ^ m - x ^ m := by
        rw [Nat.sub_mul, one_mul]
      rw [hmul]
      have hle : x ^ m ≤ x * x ^ m := Nat.le_mul_of_pos_left _ (by omega)
      omega
  have hpdvd : p ∣ x - 1 := (dvd_pow_self p (by omega : k ≠ 0)).trans hdvd
  have hxmod : x % p = 1 := by
    rcases hpdvd with ⟨t, ht⟩
    have : x = p * t + 1 := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hsummod : ∀ m : ℕ, (∑ j ∈ Finset.range m, x ^ j) % p = m % p := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hxmod, one_pow, ← Nat.add_mod]
  have hsumdvd : p ∣ ∑ j ∈ Finset.range p, x ^ j :=
    Nat.dvd_of_mod_eq_zero (by rw [hsummod p, Nat.mod_self])
  rw [← hgeom p, pow_succ]
  exact mul_dvd_mul hdvd hsumdvd

private lemma pow_dvd_two_pow_sub_one_mul_pow {p d c : ℕ} (hp : 2 ≤ p) (hc : 1 ≤ c)
    (hbase : p ^ c ∣ 2 ^ d - 1) :
    ∀ u : ℕ, p ^ (u + c) ∣ 2 ^ (d * p ^ u) - 1 := by
  intro u
  induction u with
  | zero => simpa using hbase
  | succ u ih =>
    have hstep := pow_dvd_sub_one_lift hp (Nat.one_le_two_pow) (by omega) ih
    have hexp : (2 ^ (d * p ^ u)) ^ p = 2 ^ (d * p ^ (u + 1)) := by
      rw [← pow_mul, pow_succ, mul_assoc]
    rw [hexp] at hstep
    simpa [Nat.succ_add] using hstep

private lemma sub_one_dvd_two_pow_mul {a b : ℕ} : 2 ^ a - 1 ∣ 2 ^ (a * b) - 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : 2 ^ (a * (b + 1)) - 1 = 2 ^ (a * b) * (2 ^ a - 1) + (2 ^ (a * b) - 1) := by
      rw [mul_add, mul_one, pow_add, Nat.mul_sub_left_distrib, mul_one]
      have hpos : 1 ≤ 2 ^ (a * b) := Nat.one_le_two_pow
      have hle : 2 ^ (a * b) ≤ 2 ^ (a * b) * 2 ^ a := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    rw [h1]
    exact dvd_add (dvd_mul_left _ _) ih

private lemma lte_pow_dvd_of_dvd {p d c n : ℕ} (hp : p.Prime) (hc : 1 ≤ c)
    (hndvd : ¬ (p ∣ d)) (hd : d ∣ n) (hbase : p ^ c ∣ 2 ^ d - 1) :
    p ^ (padicValNat p n + c) ∣ 2 ^ n - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let u := padicValNat p n
  have hpu : p ^ u ∣ n := pow_padicValNat_dvd
  have hcop : Nat.Coprime d (p ^ u) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right u
  have hmul : d * p ^ u ∣ n := hcop.mul_dvd_of_dvd_of_dvd hd hpu
  rcases hmul with ⟨t, ht⟩
  have hlift := pow_dvd_two_pow_sub_one_mul_pow hp.two_le hc hbase u
  change p ^ (u + c) ∣ 2 ^ n - 1
  rw [ht]
  exact hlift.trans sub_one_dvd_two_pow_mul

private lemma pow_one_add_mul_odd_prime_pow {p k a : ℕ} (hp : p.Prime) (hpodd : p % 2 = 1)
    (hk : 1 ≤ k) :
    ∃ t : ℕ, (1 + a * p ^ k) ^ p = 1 + a * p ^ (k + 1) + t * p ^ (k + 2) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hbin : (1 + a * p ^ k) ^ p =
      ∑ j ∈ Finset.range (p + 1), (a * p ^ k) ^ j * p.choose j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have hsplit : ∑ j ∈ Finset.range (p + 1), (a * p ^ k) ^ j * p.choose j =
      1 + a * p ^ (k + 1) +
        ∑ j ∈ Finset.range (p - 1), (a * p ^ k) ^ (j + 2) * p.choose (j + 2) := by
    have hp1 : p + 1 = (p - 1) + 2 := by omega
    rw [hp1, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one, Nat.choose_one_right,
      Nat.add_succ, Nat.add_zero]
    rw [pow_succ]
    ring
  have hdvd : p ^ (k + 2) ∣
      ∑ j ∈ Finset.range (p - 1), (a * p ^ k) ^ (j + 2) * p.choose (j + 2) := by
    apply Finset.dvd_sum
    intro j hj
    cases j with
    | zero =>
      have hch : p ∣ p.choose 2 := hp.dvd_choose_self (by decide) (by omega)
      have hpow : p ^ (2 * k) ∣ (a * p ^ k) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm k 2]
        exact dvd_mul_left _ _
      have hmul : p ^ (2 * k + 1) ∣ (a * p ^ k) ^ 2 * p.choose 2 := by
        rw [pow_succ]; exact mul_dvd_mul hpow hch
      exact (pow_dvd_pow p (by omega : k + 2 ≤ 2 * k + 1)).trans hmul
    | succ j =>
      have hpow : p ^ (k * (j + 3)) ∣ (a * p ^ k) ^ (j + 3) := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_left _ _
      have hle : k + 2 ≤ k * (j + 3) := by nlinarith
      exact ((pow_dvd_pow p hle).trans hpow).trans (dvd_mul_right _ _)
  rcases hdvd with ⟨t, ht⟩
  exact ⟨t, by rw [hbin, hsplit, ht]; ring⟩

private lemma two_pow_d_mul_prime_pow_mod {p d : ℕ} (hp : p.Prime) (hpodd : p % 2 = 1)
    (hbase : p ∣ 2 ^ d - 1) :
    ∀ u : ℕ, ∃ t : ℕ,
      2 ^ (d * p ^ u) = 1 + ((2 ^ d - 1) / p) * p ^ (u + 1) + t * p ^ (u + 2) := by
  intro u
  induction u with
  | zero =>
    refine ⟨0, ?_⟩
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hmul : (2 ^ d - 1) / p * p = 2 ^ d - 1 := Nat.div_mul_cancel hbase
    simp only [pow_zero, mul_one, zero_add, pow_one, zero_mul, add_zero]
    omega
  | succ u ih =>
    rcases ih with ⟨t, ht⟩
    have hexp : 2 ^ (d * p ^ (u + 1)) = (2 ^ (d * p ^ u)) ^ p := by
      rw [← pow_mul, pow_succ, mul_assoc]
    have hrew : 2 ^ (d * p ^ u) = 1 + ((2 ^ d - 1) / p + t * p) * p ^ (u + 1) := by
      rw [ht, pow_succ]; ring
    rcases pow_one_add_mul_odd_prime_pow hp hpodd (k := u + 1) (a := (2 ^ d - 1) / p + t * p)
      (by omega) with ⟨s, hs⟩
    refine ⟨t + s, ?_⟩
    rw [hexp, hrew, hs]
    have hp2 : p ^ (u + 3) = p * p ^ (u + 2) := by rw [pow_succ']
    rw [hp2]
    ring

private lemma two_pow_mul_d_mul_prime_pow_mod {p d : ℕ} (hp : p.Prime) (hpodd : p % 2 = 1)
    (hbase : p ∣ 2 ^ d - 1) (u : ℕ) :
    ∀ k : ℕ, (2 ^ (d * p ^ u * k) - 1) % p ^ (u + 2) =
      ((((2 ^ d - 1) / p) * k) % p) * p ^ (u + 1) := by
  let c := (2 ^ d - 1) / p
  have hstep : ∀ k : ℕ, ∃ t : ℕ,
      2 ^ (d * p ^ u * k) = 1 + c * k * p ^ (u + 1) + t * p ^ (u + 2) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      rcases ih with ⟨t, ht⟩
      rcases two_pow_d_mul_prime_pow_mod hp hpodd hbase u with ⟨s, hs⟩
      have hexp : 2 ^ (d * p ^ u * (k + 1)) = 2 ^ (d * p ^ u * k) * 2 ^ (d * p ^ u) := by
        rw [mul_add, mul_one, pow_add]
      rw [hexp, ht, hs]
      refine ⟨t + s + c * k * c * p ^ u + t * c * p ^ (u + 1) +
          c * k * s * p ^ (u + 1) + t * s * p ^ (u + 2), ?_⟩
      have h1 : p ^ (u + 1) = p * p ^ u := by rw [pow_succ']
      have h2 : p ^ (u + 2) = p * p * p ^ u := by rw [pow_succ', pow_succ']; ring
      change _ = 1 + c * (k + 1) * p ^ (u + 1) + _ * p ^ (u + 2)
      rw [h1, h2]
      ring
  intro k
  rcases hstep k with ⟨t, ht⟩
  have hsub : 2 ^ (d * p ^ u * k) - 1 = c * k * p ^ (u + 1) + t * p ^ (u + 2) := by omega
  rw [hsub, add_comm, mul_comm t _, Nat.mul_add_mod]
  have hdiv := (Nat.div_add_mod (c * k) p).symm
  have hrew : c * k * p ^ (u + 1) =
      p ^ (u + 2) * ((c * k) / p) + ((c * k) % p) * p ^ (u + 1) := by
    have hpu : p ^ (u + 2) = p * p ^ (u + 1) := by rw [pow_succ']
    rw [hpu]
    conv_lhs => rw [hdiv]
    ring
  rw [hrew, Nat.mul_add_mod]
  apply Nat.mod_eq_of_lt
  have hlt : (c * k) % p < p := Nat.mod_lt _ hp.pos
  have hpos : 0 < p ^ (u + 1) := pow_pos hp.pos _
  rw [show p ^ (u + 2) = p * p ^ (u + 1) by rw [pow_succ']]
  exact Nat.mul_lt_mul_of_pos_right hlt hpos

private lemma elim_general_odd_prime_lte_fractal {n p d : ℕ} (hn : 1 ≤ n)
    (hp : p.Prime) (hpodd : p % 2 = 1) (hndvd : ¬ (p ∣ d)) (hd : d ∣ n)
    (hbase : p ∣ 2 ^ d - 1)
    (hbad : p * ((((2 ^ d - 1) / p) * ((n / p ^ padicValNat p n) / d)) % p) <
      (n / p ^ padicValNat p n) % p ^ 2) :
    ¬ OMA.S_oeis_a245569.IsTerm n := by
  have : Fact p.Prime := ⟨hp⟩
  let u := padicValNat p n
  let m := n / p ^ u
  have hpu : p ^ u ∣ n := pow_padicValNat_dvd
  have hnm : n = p ^ u * m := (Nat.mul_div_cancel' hpu).symm
  have hcop : Nat.Coprime d (p ^ u) :=
    (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right u
  have hdm : d ∣ m := hcop.dvd_of_dvd_mul_left (hnm ▸ hd)
  let k := m / d
  have hmk : m = d * k := (Nat.mul_div_cancel' hdm).symm
  have hnk : n = d * p ^ u * k := by rw [hnm, hmk]; ring
  have hdvd1 : p ^ (u + 1) ∣ 2 ^ n - 1 :=
    lte_pow_dvd_of_dvd hp (by decide) hndvd hd (by simpa using hbase)
  have hndvd1 : ¬ (p ^ (u + 1) ∣ n) := by
    intro h
    have := (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mp h
    omega
  have hb1 : (2 ^ n - 1) % p ^ (u + 1) < n % p ^ (u + 1) := by
    rw [Nat.mod_eq_zero_of_dvd hdvd1]
    exact Nat.pos_of_ne_zero (fun h => hndvd1 (Nat.dvd_of_mod_eq_zero h))
  have hmod2 : (2 ^ n - 1) % p ^ (u + 2) = ((((2 ^ d - 1) / p) * k) % p) * p ^ (u + 1) := by
    rw [hnk]; exact two_pow_mul_d_mul_prime_pow_mod hp hpodd hbase u k
  have hnmod2 : n % p ^ (u + 2) = p ^ u * (m % p ^ 2) := by
    rw [hnm, pow_add, Nat.mul_mod_mul_left]
  have hb2 : (2 ^ n - 1) % p ^ (u + 2) < n % p ^ (u + 2) := by
    rw [hmod2, hnmod2, show p ^ (u + 1) = p ^ u * p by rw [pow_succ]]
    have hrew : ((((2 ^ d - 1) / p) * k) % p) * (p ^ u * p) =
        p ^ u * (p * ((((2 ^ d - 1) / p) * k) % p)) := by ring
    rw [hrew]
    exact Nat.mul_lt_mul_of_pos_left hbad (pow_pos hp.pos u)
  exact not_isTerm_of_two_borrows hn hp (by omega) (by omega) hb1 hb2

/-! ### Part 3: Explicit Wieferich exclusions (`364 ∣ n` and `1755 ∣ n`) -/

private lemma wieferich_1093 : 1093 ^ 2 ∣ 2 ^ 364 - 1 := by
  have hmod : 2 ^ 364 % 1093 ^ 2 = 1 := by
    rw [pow2_mod_200]
    rfl
  have hpos : 1 ≤ 2 ^ 364 := Nat.one_le_two_pow (n := 364)
  generalize 2 ^ 364 = x at hmod hpos ⊢
  have hdiv := Nat.div_add_mod x (1093 ^ 2)
  exact ⟨x / 1093 ^ 2, by omega⟩

private lemma wieferich_3511 : 3511 ^ 2 ∣ 2 ^ 1755 - 1 := by
  have hmod : 2 ^ 1755 % 3511 ^ 2 = 1 := by
    rw [pow2_mod_200]
    rfl
  have hpos : 1 ≤ 2 ^ 1755 := Nat.one_le_two_pow (n := 1755)
  generalize 2 ^ 1755 = x at hmod hpos ⊢
  have hdiv := Nat.div_add_mod x (3511 ^ 2)
  exact ⟨x / 3511 ^ 2, by omega⟩

private lemma not_isTerm_of_dvd_364 {n : ℕ} (hn : 1 ≤ n) (hd : 364 ∣ n) :
    ¬ OMA.S_oeis_a245569.IsTerm n := by
  have hp : Nat.Prime 1093 := by norm_num
  have : Fact (Nat.Prime 1093) := ⟨hp⟩
  have hdvd := lte_pow_dvd_of_dvd hp (by decide) (by decide) hd wieferich_1093
  have hm0 : 2 ^ n - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ n := by calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega
  have hgap : padicValNat 1093 n + 2 ≤ padicValNat 1093 (2 ^ n - 1) :=
    (padicValNat_dvd_iff_le hm0).mp hdvd
  exact not_isTerm_of_padicVal_gap hn hp hgap

private lemma not_isTerm_of_dvd_1755 {n : ℕ} (hn : 1 ≤ n) (hd : 1755 ∣ n) :
    ¬ OMA.S_oeis_a245569.IsTerm n := by
  have hp : Nat.Prime 3511 := by norm_num
  have : Fact (Nat.Prime 3511) := ⟨hp⟩
  have hdvd := lte_pow_dvd_of_dvd hp (by decide) (by decide) hd wieferich_3511
  have hm0 : 2 ^ n - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ n := by calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega
  have hgap : padicValNat 3511 n + 2 ≤ padicValNat 3511 (2 ^ n - 1) :=
    (padicValNat_dvd_iff_le hm0).mp hdvd
  exact not_isTerm_of_padicVal_gap hn hp hgap

/-! ### Part 4: Automatic borrows in bases 3 and 7 -/

private lemma auto_borrow_three_of_even {n : ℕ} (hn : 1 ≤ n) (he : 2 ∣ n) :
    (2 ^ n - 1) % 3 ^ (padicValNat 3 n + 1) < n % 3 ^ (padicValNat 3 n + 1) := by
  have hp : Nat.Prime 3 := by decide
  have : Fact (Nat.Prime 3) := ⟨hp⟩
  have hdvd : 3 ^ (padicValNat 3 n + 1) ∣ 2 ^ n - 1 :=
    lte_pow_dvd_of_dvd hp (by decide) (by decide) he (by decide)
  have hndvd : ¬ (3 ^ (padicValNat 3 n + 1) ∣ n) := by
    intro h
    have := (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mp h
    omega
  rw [Nat.mod_eq_zero_of_dvd hdvd]
  exact Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))

private lemma auto_borrow_seven_of_dvd_three {n : ℕ} (hn : 1 ≤ n) (h3 : 3 ∣ n) :
    (2 ^ n - 1) % 7 ^ (padicValNat 7 n + 1) < n % 7 ^ (padicValNat 7 n + 1) := by
  have hp : Nat.Prime 7 := by decide
  have : Fact (Nat.Prime 7) := ⟨hp⟩
  have hdvd : 7 ^ (padicValNat 7 n + 1) ∣ 2 ^ n - 1 :=
    lte_pow_dvd_of_dvd hp (by decide) (by decide) h3 (by decide)
  have hndvd : ¬ (7 ^ (padicValNat 7 n + 1) ∣ n) := by
    intro h
    have := (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mp h
    omega
  rw [Nat.mod_eq_zero_of_dvd hdvd]
  exact Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))

private lemma auto_borrow_three_of_mod_six_eq_five {n : ℕ} (h5 : n % 6 = 5) :
    (2 ^ n - 1) % 3 ^ 1 < n % 3 ^ 1 := by
  have hper : (2 ^ n - 1) % 3 = (2 ^ (n % 2) - 1) % 3 :=
    two_pow_sub_one_mod (by decide) (by decide) (by decide) n
  have hn2 : n % 2 = 1 := by omega
  have hn3 : n % 3 = 2 := by omega
  rw [pow_one, hper, hn2, hn3]
  decide

private lemma auto_borrow_seven_of_mod_six_eq_one {n : ℕ} (h1 : n % 6 = 1) (h7 : 2 ≤ n % 7) :
    (2 ^ n - 1) % 7 ^ 1 < n % 7 ^ 1 := by
  have hper : (2 ^ n - 1) % 7 = (2 ^ (n % 3) - 1) % 7 :=
    two_pow_sub_one_mod (by decide) (by decide) (by decide) n
  have hn3 : n % 3 = 1 := by omega
  rw [pow_one, hper, hn3]
  omega


private lemma auto_borrow_five_of_mod_twenty {n : ℕ}
    (h : (n % 4 = 1 ∧ 2 ≤ n % 5) ∨ (n % 4 = 3 ∧ 3 ≤ n % 5)) :
    (2 ^ n - 1) % 5 ^ 1 < n % 5 ^ 1 := by
  have hper : (2 ^ n - 1) % 5 = (2 ^ (n % 4) - 1) % 5 :=
    two_pow_sub_one_mod (by decide) (by decide) (by decide) n
  rw [pow_one, hper]
  rcases h with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h4] <;> omega

private lemma squarefree_mersenne_div_gcd {n : ℕ} (hn : 1 ≤ n)
    (ht : OMA.S_oeis_a245569.IsTerm n) :
    Squarefree ((2 ^ n - 1) / Nat.gcd (2 ^ n - 1) n) := by
  have hchoose : (2 ^ n - 1) * Nat.choose (2 ^ n - 2) (n - 1) =
      Nat.choose (2 ^ n - 1) n * n := by
    have h2 : 2 ≤ 2 ^ n := by calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    have h := Nat.add_one_mul_choose_eq (n := 2 ^ n - 2) (k := n - 1)
    have h1 : 2 ^ n - 2 + 1 = 2 ^ n - 1 := by omega
    have h2' : n - 1 + 1 = n := by omega
    rw [h1, h2'] at h
    exact h
  let g := Nat.gcd (2 ^ n - 1) n
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hg1 : g ∣ 2 ^ n - 1 := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ n := Nat.gcd_dvd_right _ _
  have hdiv : ((2 ^ n - 1) / g) * Nat.choose (2 ^ n - 2) (n - 1) =
      Nat.choose (2 ^ n - 1) n * (n / g) := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    calc g * (((2 ^ n - 1) / g) * Nat.choose (2 ^ n - 2) (n - 1))
        = (g * ((2 ^ n - 1) / g)) * Nat.choose (2 ^ n - 2) (n - 1) := by ring
      _ = (2 ^ n - 1) * Nat.choose (2 ^ n - 2) (n - 1) := by rw [Nat.mul_div_cancel' hg1]
      _ = Nat.choose (2 ^ n - 1) n * n := hchoose
      _ = Nat.choose (2 ^ n - 1) n * (g * (n / g)) := by rw [Nat.mul_div_cancel' hg2]
      _ = g * (Nat.choose (2 ^ n - 1) n * (n / g)) := by ring
  have hcop : Nat.Coprime ((2 ^ n - 1) / g) (n / g) := Nat.coprime_div_gcd_div_gcd hgpos
  have hdvd_mul : (2 ^ n - 1) / g ∣ Nat.choose (2 ^ n - 1) n * (n / g) :=
    ⟨Nat.choose (2 ^ n - 2) (n - 1), hdiv.symm⟩
  have hdvd : (2 ^ n - 1) / g ∣ Nat.choose (2 ^ n - 1) n :=
    hcop.dvd_of_dvd_mul_right hdvd_mul
  exact ht.squarefree_of_dvd hdvd

private lemma squarefree_mersenne_of_prime {q : ℕ} (hq : q.Prime) (hqodd : q % 2 = 1)
    (ht : OMA.S_oeis_a245569.IsTerm q) :
    Squarefree (2 ^ q - 1) := by
  have : Fact q.Prime := ⟨hq⟩
  have hfermat : (2 : ZMod q) ^ q = 2 := ZMod.pow_card (2 : ZMod q)
  have hmod : 2 ^ q % q = 2 % q := by
    have hz : ((2 ^ q : ℕ) : ZMod q) = ((2 : ℕ) : ZMod q) := by simp [hfermat]
    exact (ZMod.natCast_eq_natCast_iff' _ _ q).mp hz
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have h2mod : 2 % q = 2 := Nat.mod_eq_of_lt (by omega)
  have hndvd : ¬ (q ∣ 2 ^ q - 1) := by
    intro hd
    have hpos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    rcases hd with ⟨t, ht'⟩
    have h2q : 2 ^ q = q * t + 1 := by omega
    have h1 : 2 ^ q % q = 1 := by rw [h2q, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  have hgcd : Nat.gcd (2 ^ q - 1) q = 1 :=
    (hq.coprime_iff_not_dvd.mpr hndvd).symm
  have hsq := squarefree_mersenne_div_gcd hq.one_le ht
  simpa [hgcd] using hsq

/-! ### Part 5: Kernel-verified exact non-existence on `57 < n ≤ 20000` -/

private lemma not_isTerm_of_count_ge_two {m p Q r : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    (hQodd : Q % 2 = 1) (hQ1 : 1 < Q) (hr : 2 ^ m % Q = r)
    (l : List (ℕ × ℕ))
    (hl : ∀ x ∈ l, 1 ≤ x.1 ∧ x.2 = p ^ x.1 ∧ x.2 ∣ Q)
    (hnodup : (l.map Prod.fst).Nodup)
    (hcnt : 2 ≤ l.countP (fun x => decide ((r - 1) % x.2 < m % x.2))) :
    ¬ OMA.S_oeis_a245569.IsTerm m := by
  rw [List.countP_eq_length_filter] at hcnt
  match hf : l.filter (fun x => decide ((r - 1) % x.2 < m % x.2)) with
  | [] => rw [hf] at hcnt; simp at hcnt
  | [_] => rw [hf] at hcnt; simp at hcnt
  | a :: b :: rest =>
    have ha_mem : a ∈ l.filter (fun x => decide ((r - 1) % x.2 < m % x.2)) := by rw [hf]; simp
    have hb_mem : b ∈ l.filter (fun x => decide ((r - 1) % x.2 < m % x.2)) := by rw [hf]; simp
    rw [List.mem_filter] at ha_mem hb_mem
    obtain ⟨ha1, ha2, haQ⟩ := hl a ha_mem.1
    obtain ⟨hb1, hb2, hbQ⟩ := hl b hb_mem.1
    have hab_ne : a.1 ≠ b.1 := by
      have hsub : (l.filter (fun x => decide ((r - 1) % x.2 < m % x.2))).Sublist l :=
        List.filter_sublist
      have hnd : ((l.filter (fun x => decide ((r - 1) % x.2 < m % x.2))).map Prod.fst).Nodup :=
        hnodup.sublist (hsub.map Prod.fst)
      rw [hf] at hnd
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      exact hnd.1.1
    have hba : (2 ^ m - 1) % p ^ a.1 < m % p ^ a.1 := by
      rw [← ha2, sub_one_mod_of_pow_mod haQ hQodd hQ1 hr]
      exact of_decide_eq_true ha_mem.2
    have hbb : (2 ^ m - 1) % p ^ b.1 < m % p ^ b.1 := by
      rw [← hb2, sub_one_mod_of_pow_mod hbQ hQodd hQ1 hr]
      exact of_decide_eq_true hb_mem.2
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact not_isTerm_of_two_borrows hm hp ha1 hlt hba hbb
    · exact not_isTerm_of_two_borrows hm hp hb1 hgt hbb hba

private lemma not_isTerm_of_b3_ge_two {m a3 : ℕ} (hm : 1 ≤ m) (h3 : 2 ^ m % 19683 = a3)
    (hcnt : Nat.ble 2 (
      (if Nat.blt ((a3 - 1) % 3) (m % 3) then 1 else 0) +
      (if Nat.blt ((a3 - 1) % 9) (m % 9) then 1 else 0) +
      (if Nat.blt ((a3 - 1) % 27) (m % 27) then 1 else 0) +
      (if Nat.blt ((a3 - 1) % 81) (m % 81) then 1 else 0) +
      (if Nat.blt ((a3 - 1) % 243) (m % 243) then 1 else 0) +
      (if Nat.blt ((a3 - 1) % 729) (m % 729) then 1 else 0) +
      (if Nat.blt ((a3 - 1) % 2187) (m % 2187) then 1 else 0) +
      (if Nat.blt ((a3 - 1) % 6561) (m % 6561) then 1 else 0) +
      (if Nat.blt ((a3 - 1) % 19683) (m % 19683) then 1 else 0)) = true) :
    ¬ OMA.S_oeis_a245569.IsTerm m := by
  have hle : 2 ≤ ([(1, 3), (2, 9), (3, 27), (4, 81), (5, 243), (6, 729),
      (7, 2187), (8, 6561), (9, 19683)] : List (ℕ × ℕ)).countP
      (fun x => decide ((a3 - 1) % x.2 < m % x.2)) := by
    have hble := Nat.le_of_ble_eq_true hcnt
    simp only [List.countP_cons, List.countP_nil, Nat.blt_eq, decide_eq_true_eq] at hble ⊢
    omega
  exact not_isTerm_of_count_ge_two hm (by decide : Nat.Prime 3)
    (by decide) (by decide) h3 _ (by decide) (by decide) hle

private lemma not_isTerm_of_b5_ge_two {m a5 : ℕ} (hm : 1 ≤ m) (h5 : 2 ^ m % 15625 = a5)
    (hcnt : Nat.ble 2 (
      (if Nat.blt ((a5 - 1) % 5) (m % 5) then 1 else 0) +
      (if Nat.blt ((a5 - 1) % 25) (m % 25) then 1 else 0) +
      (if Nat.blt ((a5 - 1) % 125) (m % 125) then 1 else 0) +
      (if Nat.blt ((a5 - 1) % 625) (m % 625) then 1 else 0) +
      (if Nat.blt ((a5 - 1) % 3125) (m % 3125) then 1 else 0) +
      (if Nat.blt ((a5 - 1) % 15625) (m % 15625) then 1 else 0)) = true) :
    ¬ OMA.S_oeis_a245569.IsTerm m := by
  have hle : 2 ≤ ([(1, 5), (2, 25), (3, 125), (4, 625), (5, 3125), (6, 15625)] :
      List (ℕ × ℕ)).countP (fun x => decide ((a5 - 1) % x.2 < m % x.2)) := by
    have hble := Nat.le_of_ble_eq_true hcnt
    simp only [List.countP_cons, List.countP_nil, Nat.blt_eq, decide_eq_true_eq] at hble ⊢
    omega
  exact not_isTerm_of_count_ge_two hm (by decide : Nat.Prime 5)
    (by decide) (by decide) h5 _ (by decide) (by decide) hle

private lemma not_isTerm_of_b7_ge_two {m a7 : ℕ} (hm : 1 ≤ m) (h7 : 2 ^ m % 16807 = a7)
    (hcnt : Nat.ble 2 (
      (if Nat.blt ((a7 - 1) % 7) (m % 7) then 1 else 0) +
      (if Nat.blt ((a7 - 1) % 49) (m % 49) then 1 else 0) +
      (if Nat.blt ((a7 - 1) % 343) (m % 343) then 1 else 0) +
      (if Nat.blt ((a7 - 1) % 2401) (m % 2401) then 1 else 0) +
      (if Nat.blt ((a7 - 1) % 16807) (m % 16807) then 1 else 0)) = true) :
    ¬ OMA.S_oeis_a245569.IsTerm m := by
  have hle : 2 ≤ ([(1, 7), (2, 49), (3, 343), (4, 2401), (5, 16807)] :
      List (ℕ × ℕ)).countP (fun x => decide ((a7 - 1) % x.2 < m % x.2)) := by
    have hble := Nat.le_of_ble_eq_true hcnt
    simp only [List.countP_cons, List.countP_nil, Nat.blt_eq, decide_eq_true_eq] at hble ⊢
    omega
  exact not_isTerm_of_count_ge_two hm (by decide : Nat.Prime 7)
    (by decide) (by decide) h7 _ (by decide) (by decide) hle

private lemma sweep_chunk (steps : ℕ) :
    ∀ n r3 r5 r7 : ℕ, ∀ es : List ℕ,
      2 ^ n % 19683 = r3 → 2 ^ n % 15625 = r5 → 2 ^ n % 16807 = r7 →
      (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → List ℕ → Bool)
        (fun _ _ _ _ _ => true)
        (fun _ ih m a3 a5 a7 xs =>
          let n3 := (2 * a3) % 19683
          let n5 := (2 * a5) % 15625
          let n7 := (2 * a7) % 16807
          match xs with
          | e :: rest =>
            if Nat.beq m e then ih (m + 1) n3 n5 n7 rest
            else
              (Nat.ble 2 (
                (if Nat.blt ((a3 - 1) % 3) (m % 3) then 1 else 0) +
                (if Nat.blt ((a3 - 1) % 9) (m % 9) then 1 else 0) +
                (if Nat.blt ((a3 - 1) % 27) (m % 27) then 1 else 0) +
                (if Nat.blt ((a3 - 1) % 81) (m % 81) then 1 else 0) +
                (if Nat.blt ((a3 - 1) % 243) (m % 243) then 1 else 0) +
                (if Nat.blt ((a3 - 1) % 729) (m % 729) then 1 else 0) +
                (if Nat.blt ((a3 - 1) % 2187) (m % 2187) then 1 else 0) +
                (if Nat.blt ((a3 - 1) % 6561) (m % 6561) then 1 else 0) +
                (if Nat.blt ((a3 - 1) % 19683) (m % 19683) then 1 else 0)) ||
              Nat.ble 2 (
                (if Nat.blt ((a5 - 1) % 5) (m % 5) then 1 else 0) +
                (if Nat.blt ((a5 - 1) % 25) (m % 25) then 1 else 0) +
                (if Nat.blt ((a5 - 1) % 125) (m % 125) then 1 else 0) +
                (if Nat.blt ((a5 - 1) % 625) (m % 625) then 1 else 0) +
                (if Nat.blt ((a5 - 1) % 3125) (m % 3125) then 1 else 0) +
                (if Nat.blt ((a5 - 1) % 15625) (m % 15625) then 1 else 0)) ||
              Nat.ble 2 (
                (if Nat.blt ((a7 - 1) % 7) (m % 7) then 1 else 0) +
                (if Nat.blt ((a7 - 1) % 49) (m % 49) then 1 else 0) +
                (if Nat.blt ((a7 - 1) % 343) (m % 343) then 1 else 0) +
                (if Nat.blt ((a7 - 1) % 2401) (m % 2401) then 1 else 0) +
                (if Nat.blt ((a7 - 1) % 16807) (m % 16807) then 1 else 0))) &&
              ih (m + 1) n3 n5 n7 (e :: rest)
          | [] =>
            (Nat.ble 2 (
              (if Nat.blt ((a3 - 1) % 3) (m % 3) then 1 else 0) +
              (if Nat.blt ((a3 - 1) % 9) (m % 9) then 1 else 0) +
              (if Nat.blt ((a3 - 1) % 27) (m % 27) then 1 else 0) +
              (if Nat.blt ((a3 - 1) % 81) (m % 81) then 1 else 0) +
              (if Nat.blt ((a3 - 1) % 243) (m % 243) then 1 else 0) +
              (if Nat.blt ((a3 - 1) % 729) (m % 729) then 1 else 0) +
              (if Nat.blt ((a3 - 1) % 2187) (m % 2187) then 1 else 0) +
              (if Nat.blt ((a3 - 1) % 6561) (m % 6561) then 1 else 0) +
              (if Nat.blt ((a3 - 1) % 19683) (m % 19683) then 1 else 0)) ||
            Nat.ble 2 (
              (if Nat.blt ((a5 - 1) % 5) (m % 5) then 1 else 0) +
              (if Nat.blt ((a5 - 1) % 25) (m % 25) then 1 else 0) +
              (if Nat.blt ((a5 - 1) % 125) (m % 125) then 1 else 0) +
              (if Nat.blt ((a5 - 1) % 625) (m % 625) then 1 else 0) +
              (if Nat.blt ((a5 - 1) % 3125) (m % 3125) then 1 else 0) +
              (if Nat.blt ((a5 - 1) % 15625) (m % 15625) then 1 else 0)) ||
            Nat.ble 2 (
              (if Nat.blt ((a7 - 1) % 7) (m % 7) then 1 else 0) +
              (if Nat.blt ((a7 - 1) % 49) (m % 49) then 1 else 0) +
              (if Nat.blt ((a7 - 1) % 343) (m % 343) then 1 else 0) +
              (if Nat.blt ((a7 - 1) % 2401) (m % 2401) then 1 else 0) +
              (if Nat.blt ((a7 - 1) % 16807) (m % 16807) then 1 else 0))) &&
            ih (m + 1) n3 n5 n7 [])
        steps n r3 r5 r7 es) = true →
      ∀ m, n ≤ m → m < n + steps → 1 ≤ m → m ∉ es → ¬ OMA.S_oeis_a245569.IsTerm m := by
  induction steps with
  | zero => intro n _ _ _ _ _ _ _ _ m hle hlt; omega
  | succ s ih =>
    intro n r3 r5 r7 es h3 h5 h7 hcheck m hle hlt hm1 hnotE
    have h3' : 2 ^ (n + 1) % 19683 = (2 * r3) % 19683 := by
      rw [pow_succ', Nat.mul_mod, h3, show 2 % 19683 = 2 by decide]
    have h5' : 2 ^ (n + 1) % 15625 = (2 * r5) % 15625 := by
      rw [pow_succ', Nat.mul_mod, h5, show 2 % 15625 = 2 by decide]
    have h7' : 2 ^ (n + 1) % 16807 = (2 * r7) % 16807 := by
      rw [pow_succ', Nat.mul_mod, h7, show 2 % 16807 = 2 by decide]
    cases es with
    | nil =>
      change ((_ || _ || _) && _) = true at hcheck
      rw [Bool.and_eq_true] at hcheck
      by_cases hmn : m = n
      · subst hmn
        have hcur := hcheck.1
        simp only [Bool.or_eq_true] at hcur
        rcases hcur with (hc3 | hc5) | hc7
        · exact not_isTerm_of_b3_ge_two hm1 h3 hc3
        · exact not_isTerm_of_b5_ge_two hm1 h5 hc5
        · exact not_isTerm_of_b7_ge_two hm1 h7 hc7
      · exact ih (n + 1) _ _ _ [] h3' h5' h7' hcheck.2 m (by omega) (by omega) hm1 (by simp)
    | cons e rest =>
      change (if Nat.beq n e then _ else (_ || _ || _) && _) = true at hcheck
      by_cases hne : Nat.beq n e = true
      · rw [if_pos hne] at hcheck
        have heq : n = e := Nat.eq_of_beq_eq_true hne
        have hmn : m ≠ n := fun h => hnotE (by simp [h, heq])
        have hnotRest : m ∉ rest := fun h => hnotE (List.mem_cons_of_mem e h)
        exact ih (n + 1) _ _ _ rest h3' h5' h7' hcheck m (by omega) (by omega) hm1 hnotRest
      · rw [if_neg hne] at hcheck
        rw [Bool.and_eq_true] at hcheck
        by_cases hmn : m = n
        · subst hmn
          have hcur := hcheck.1
          simp only [Bool.or_eq_true] at hcur
          rcases hcur with (hc3 | hc5) | hc7
          · exact not_isTerm_of_b3_ge_two hm1 h3 hc3
          · exact not_isTerm_of_b5_ge_two hm1 h5 hc5
          · exact not_isTerm_of_b7_ge_two hm1 h7 hc7
        · exact ih (n + 1) _ _ _ (e :: rest) h3' h5' h7' hcheck.2 m (by omega) (by omega) hm1 hnotE

private lemma not_isTerm_of_witness_20000 {n p i j : ℕ}
    (h1 : 1 ≤ n)
    (hp : p ∈ ([11, 13, 17, 19, 23, 31, 37] : List ℕ))
    (hi : 1 ≤ i) (hij : i < j)
    (hbi : ((((2 ^ 200 % p ^ i) ^ (n / 200) % p ^ i) * (2 ^ (n % 200) % p ^ i)) % p ^ i - 1) %
      p ^ i < n % p ^ i)
    (hbj : ((((2 ^ 200 % p ^ j) ^ (n / 200) % p ^ j) * (2 ^ (n % 200) % p ^ j)) % p ^ j - 1) %
      p ^ j < n % p ^ j) :
    ¬ OMA.S_oeis_a245569.IsTerm n := by
  have hprime : p.Prime := by
    have hall : ∀ q ∈ ([11, 13, 17, 19, 23, 31, 37] : List ℕ), q.Prime := by decide
    exact hall p hp
  have hpodd : p % 2 = 1 := by
    have hall : ∀ q ∈ ([11, 13, 17, 19, 23, 31, 37] : List ℕ), q % 2 = 1 := by decide
    exact hall p hp
  have hpow_odd : ∀ k : ℕ, p ^ k % 2 = 1 := by
    intro k; rw [Nat.pow_mod, hpodd, one_pow]; rfl
  have hpow_gt1 : ∀ k : ℕ, 1 ≤ k → 1 < p ^ k := by
    intro k hk
    calc 1 < p := hprime.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hprime.pos hk
  have hri : (2 ^ n - 1) % p ^ i =
      ((((2 ^ 200 % p ^ i) ^ (n / 200) % p ^ i) * (2 ^ (n % 200) % p ^ i)) % p ^ i - 1) % p ^ i :=
    sub_one_mod_of_pow_mod dvd_rfl (hpow_odd i) (hpow_gt1 i hi) (pow2_mod_200 (p ^ i) n)
  have hrj : (2 ^ n - 1) % p ^ j =
      ((((2 ^ 200 % p ^ j) ^ (n / 200) % p ^ j) * (2 ^ (n % 200) % p ^ j)) % p ^ j - 1) % p ^ j :=
    sub_one_mod_of_pow_mod dvd_rfl (hpow_odd j) (hpow_gt1 j (by omega)) (pow2_mod_200 (p ^ j) n)
  exact not_isTerm_of_two_borrows h1 hprime hi hij (hri ▸ hbi) (hrj ▸ hbj)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private lemma no_term_in_range_20000 {n : ℕ} (h57 : 57 < n) (hle : n ≤ 20000) :
    ¬ OMA.S_oeis_a245569.IsTerm n := by
  let E : List ℕ := [60, 81, 91, 101, 105, 115, 127, 270, 271, 301, 352, 405, 451, 501, 666, 731, 735, 753, 757, 784, 810, 817, 1071, 1135, 1509, 2254, 2511, 3171, 3358, 4375, 5157, 5202, 6291, 7579, 9751, 10005, 12510, 16884, 17547, 19771, 19800, 19926, 19927, 19955]
  by_cases hE : n ∈ E
  · let W : List (ℕ × ℕ × ℕ × ℕ) := [
      (60, 13, 1, 2), (81, 11, 1, 2), (91, 11, 1, 2), (101, 11, 1, 2), (105, 37, 1, 2),
      (115, 13, 1, 2), (127, 19, 1, 2), (270, 17, 1, 2), (271, 13, 1, 2), (301, 11, 1, 2),
      (352, 31, 1, 2), (405, 11, 2, 3), (451, 17, 1, 2), (501, 11, 1, 3), (666, 19, 1, 2),
      (731, 13, 2, 3), (735, 23, 1, 2), (753, 23, 1, 2), (757, 11, 1, 3), (784, 11, 2, 3),
      (810, 17, 1, 2), (817, 11, 3, 4), (1071, 11, 1, 2), (1135, 13, 2, 3), (1509, 13, 2, 3),
      (2254, 11, 1, 2), (2511, 11, 1, 2), (3171, 11, 1, 2), (3358, 11, 1, 3), (4375, 13, 2, 3),
      (5157, 11, 1, 3), (5202, 11, 1, 2), (6291, 11, 1, 2), (7579, 17, 1, 3), (9751, 11, 1, 2),
      (10005, 13, 1, 2), (12510, 11, 1, 3), (16884, 11, 1, 2), (17547, 13, 1, 2), (19771, 11, 1, 2),
      (19800, 11, 2, 3), (19926, 11, 2, 3), (19927, 11, 2, 3), (19955, 11, 2, 3)]
    have hcov : ∀ m ∈ E, ∃ w ∈ W, w.1 = m := by decide
    have hW : ∀ w ∈ W,
        1 ≤ w.1 ∧ w.2.1 ∈ ([11, 13, 17, 19, 23, 31, 37] : List ℕ) ∧
        1 ≤ w.2.2.1 ∧ w.2.2.1 < w.2.2.2 ∧
        ((((2 ^ 200 % w.2.1 ^ w.2.2.1) ^ (w.1 / 200) % w.2.1 ^ w.2.2.1) *
          (2 ^ (w.1 % 200) % w.2.1 ^ w.2.2.1)) % w.2.1 ^ w.2.2.1 - 1) % w.2.1 ^ w.2.2.1 <
            w.1 % w.2.1 ^ w.2.2.1 ∧
        ((((2 ^ 200 % w.2.1 ^ w.2.2.2) ^ (w.1 / 200) % w.2.1 ^ w.2.2.2) *
          (2 ^ (w.1 % 200) % w.2.1 ^ w.2.2.2)) % w.2.1 ^ w.2.2.2 - 1) % w.2.1 ^ w.2.2.2 <
            w.1 % w.2.1 ^ w.2.2.2 := by decide
    obtain ⟨w, hwW, hwn⟩ := hcov n hE
    obtain ⟨h1, hp, hi, hij, hbi, hbj⟩ := hW w hwW
    rw [← hwn]
    exact not_isTerm_of_witness_20000 h1 hp hi hij hbi hbj
  · have hnot : ∀ xs : List ℕ, (∀ x ∈ xs, x ∈ E) → n ∉ xs := fun xs hsub h => hE (hsub n h)
    by_cases hc0 : n < 558
    · exact sweep_chunk 500 58 7630 8619 16683 [60, 81, 91, 101, 105, 115, 127, 270, 271, 301, 352, 405, 451, 501]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc0 (by omega) (hnot _ (by decide))
    by_cases hc1 : n < 1058
    · exact sweep_chunk 500 558 14851 3619 14974 [666, 731, 735, 753, 757, 784, 810, 817]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc1 (by omega) (hnot _ (by decide))
    by_cases hc2 : n < 1558
    · exact sweep_chunk 500 1058 17950 14244 14515 [1071, 1135, 1509]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc2 (by omega) (hnot _ (by decide))
    by_cases hc3 : n < 2058
    · exact sweep_chunk 500 1558 5452 9244 6239 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc3 (by omega) (by simp)
    by_cases hc4 : n < 2558
    · exact sweep_chunk 500 2058 2656 4244 4803 [2254, 2511]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc4 (by omega) (hnot _ (by decide))
    by_cases hc5 : n < 3058
    · exact sweep_chunk 500 2558 4081 14869 1467 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc5 (by omega) (by simp)
    by_cases hc6 : n < 3558
    · exact sweep_chunk 500 3058 2869 9869 7996 [3171, 3358]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc6 (by omega) (hnot _ (by decide))
    by_cases hc7 : n < 4058
    · exact sweep_chunk 500 3558 7795 4869 10851 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc7 (by omega) (by simp)
    by_cases hc8 : n < 4558
    · exact sweep_chunk 500 4058 4144 15494 16594 [4375]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc8 (by omega) (hnot _ (by decide))
    by_cases hc9 : n < 5058
    · exact sweep_chunk 500 4558 18106 10494 14065 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc9 (by omega) (by simp)
    by_cases hc10 : n < 5558
    · exact sweep_chunk 500 5058 17875 5494 6364 [5157, 5202]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc10 (by omega) (hnot _ (by decide))
    by_cases hc11 : n < 6058
    · exact sweep_chunk 500 5558 1372 494 5702 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc11 (by omega) (by simp)
    by_cases hc12 : n < 6558
    · exact sweep_chunk 500 6058 16900 11119 2151 [6291]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc12 (by omega) (hnot _ (by decide))
    by_cases hc13 : n < 7058
    · exact sweep_chunk 500 6558 7381 6119 7806 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc13 (by omega) (by simp)
    by_cases hc14 : n < 7558
    · exact sweep_chunk 500 7058 5242 1119 3434 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc14 (by omega) (by simp)
    by_cases hc15 : n < 8058
    · exact sweep_chunk 500 7558 10915 11744 2781 [7579]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc15 (by omega) (hnot _ (by decide))
    by_cases hc16 : n < 8558
    · exact sweep_chunk 500 8058 16408 6744 7631 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc16 (by omega) (by simp)
    by_cases hc17 : n < 9058
    · exact sweep_chunk 500 8558 12109 1744 15621 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc17 (by omega) (by simp)
    by_cases hc18 : n < 9558
    · exact sweep_chunk 500 9058 18376 12369 15269 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc18 (by omega) (by simp)
    by_cases hc19 : n < 10058
    · exact sweep_chunk 500 9558 12880 7369 7897 [9751, 10005]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc19 (by omega) (hnot _ (by decide))
    by_cases hc20 : n < 10558
    · exact sweep_chunk 500 10058 5206 2369 2475 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc20 (by omega) (by simp)
    by_cases hc21 : n < 11058
    · exact sweep_chunk 500 10558 5020 12994 7716 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc21 (by omega) (by simp)
    by_cases hc22 : n < 11558
    · exact sweep_chunk 500 11058 10648 7994 3459 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc22 (by omega) (by simp)
    by_cases hc23 : n < 12058
    · exact sweep_chunk 500 11558 13693 2994 13045 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc23 (by omega) (by simp)
    by_cases hc24 : n < 12558
    · exact sweep_chunk 500 12058 2194 13619 1045 [12510]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc24 (by omega) (hnot _ (by decide))
    by_cases hc25 : n < 13058
    · exact sweep_chunk 500 12558 10441 8619 15583 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc25 (by omega) (by simp)
    by_cases hc26 : n < 13558
    · exact sweep_chunk 500 13058 14242 3619 340 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc26 (by omega) (by simp)
    by_cases hc27 : n < 14058
    · exact sweep_chunk 500 13558 8440 14244 1773 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc27 (by omega) (by simp)
    by_cases hc28 : n < 14558
    · exact sweep_chunk 500 14058 19549 9244 7911 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc28 (by omega) (by simp)
    by_cases hc29 : n < 15058
    · exact sweep_chunk 500 14558 9769 4244 6206 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc29 (by omega) (by simp)
    by_cases hc30 : n < 15558
    · exact sweep_chunk 500 15058 9178 14869 2011 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc30 (by omega) (by simp)
    by_cases hc31 : n < 16058
    · exact sweep_chunk 500 15558 12457 9869 4110 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc31 (by omega) (by simp)
    by_cases hc32 : n < 16558
    · exact sweep_chunk 500 16058 9751 4869 10063 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc32 (by omega) (by simp)
    by_cases hc33 : n < 17058
    · exact sweep_chunk 500 16558 16072 15494 13078 [16884]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc33 (by omega) (hnot _ (by decide))
    by_cases hc34 : n < 17558
    · exact sweep_chunk 500 17058 9577 10494 3837 [17547]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc34 (by omega) (hnot _ (by decide))
    by_cases hc35 : n < 18058
    · exact sweep_chunk 500 17558 10543 5494 12940 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc35 (by omega) (by simp)
    by_cases hc36 : n < 18558
    · exact sweep_chunk 500 18058 7981 494 15080 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc36 (by omega) (by simp)
    by_cases hc37 : n < 19058
    · exact sweep_chunk 500 18558 18199 11119 16353 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc37 (by omega) (by simp)
    by_cases hc38 : n < 19558
    · exact sweep_chunk 500 19058 15061 6119 3861 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) hc38 (by omega) (by simp)
    · exact sweep_chunk 500 19558 9691 1119 7331 [19771, 19800, 19926, 19927, 19955]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) (by omega) (by omega) (hnot _ (by decide))

/-! ### Part 6: Low-digit sieve elimination helper -/

private lemma not_isTerm_of_low_digit_fail {n : ℕ} (hn : 1 ≤ n)
    (hfail : ¬ (∀ pk ∈ ([(3, 6), (5, 4), (7, 4), (11, 2), (13, 2),
        (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2)] : List (ℕ × ℕ)),
      ∀ i j, 1 ≤ i → i < j → j ≤ pk.2 →
        ¬ ((2 ^ n - 1) % pk.1 ^ i < n % pk.1 ^ i ∧ (2 ^ n - 1) % pk.1 ^ j < n % pk.1 ^ j))) :
    ¬ OMA.S_oeis_a245569.IsTerm n := by
  push Not at hfail
  obtain ⟨pk, hpk, i, j, hi, hij, _, hbi, hbj⟩ := hfail
  have hprime : pk.1.Prime := by
    have hall : ∀ x ∈ ([(3, 6), (5, 4), (7, 4), (11, 2), (13, 2),
        (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2)] : List (ℕ × ℕ)), x.1.Prime := by decide
    exact hall pk hpk
  exact not_isTerm_of_two_borrows hn hprime hi hij hbi hbj

/-! ### Part 7: Four-regime structural hypotheses `H1`..`H4` and main reduction theorem -/

/-- Base-3 automatic-borrow regime (`2 ∣ n ∨ n % 6 = 5`, 4/6 of all integers): since one base-3
borrow is established unconditionally at `i₀ = if 2 ∣ n then padicValNat 3 n + 1 else 1`, every
`n > 20000` surviving Mersenne-quotient squarefreeness, all universal odd-prime LTE fractal
obstructions, and the 99.89% low-digit sieve needs only ONE additional base-3 borrow (or two
Kummer borrows at some prime). -/
def H1 : Prop :=
  ∀ n : ℕ, 20000 < n → (2 ∣ n ∨ n % 6 = 5) →
    Squarefree ((2 ^ n - 1) / Nat.gcd (2 ^ n - 1) n) →
    ¬ (364 ∣ n) → ¬ (1755 ∣ n) →
    (∀ p d : ℕ, p.Prime → p % 2 = 1 → ¬ (p ∣ d) → d ∣ n → p ∣ 2 ^ d - 1 →
      (n / p ^ padicValNat p n) % p ^ 2 ≤
        p * ((((2 ^ d - 1) / p) * ((n / p ^ padicValNat p n) / d)) % p)) →
    (∀ pk ∈ ([(3, 6), (5, 4), (7, 4), (11, 2), (13, 2),
        (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2)] : List (ℕ × ℕ)),
      ∀ i j, 1 ≤ i → i < j → j ≤ pk.2 →
        ¬ ((2 ^ n - 1) % pk.1 ^ i < n % pk.1 ^ i ∧ (2 ^ n - 1) % pk.1 ^ j < n % pk.1 ^ j)) →
    (∃ j : ℕ, 1 ≤ j ∧ j ≠ (if 2 ∣ n then padicValNat 3 n + 1 else 1) ∧
      (2 ^ n - 1) % 3 ^ j < n % 3 ^ j) ∨
    (∃ p i j : ℕ, p.Prime ∧ 1 ≤ i ∧ i < j ∧
      (2 ^ n - 1) % p ^ i < n % p ^ i ∧ (2 ^ n - 1) % p ^ j < n % p ^ j)

/-- Base-7 automatic-borrow regime (`n % 6 = 3 ∨ (n % 6 = 1 ∧ 2 ≤ n % 7)`, 12/42 of all integers):
since one base-7 borrow is established unconditionally at
`i₀ = if 3 ∣ n then padicValNat 7 n + 1 else 1`, every `n > 20000` surviving Mersenne-quotient
squarefreeness, all universal odd-prime LTE fractal obstructions, and the 99.89% low-digit sieve
needs only ONE additional base-7 borrow (or two Kummer borrows at some prime). -/
def H2 : Prop :=
  ∀ n : ℕ, 20000 < n → (n % 6 = 3 ∨ (n % 6 = 1 ∧ 2 ≤ n % 7)) →
    Squarefree ((2 ^ n - 1) / Nat.gcd (2 ^ n - 1) n) →
    ¬ (364 ∣ n) → ¬ (1755 ∣ n) →
    (∀ p d : ℕ, p.Prime → p % 2 = 1 → ¬ (p ∣ d) → d ∣ n → p ∣ 2 ^ d - 1 →
      (n / p ^ padicValNat p n) % p ^ 2 ≤
        p * ((((2 ^ d - 1) / p) * ((n / p ^ padicValNat p n) / d)) % p)) →
    (∀ pk ∈ ([(3, 6), (5, 4), (7, 4), (11, 2), (13, 2),
        (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2)] : List (ℕ × ℕ)),
      ∀ i j, 1 ≤ i → i < j → j ≤ pk.2 →
        ¬ ((2 ^ n - 1) % pk.1 ^ i < n % pk.1 ^ i ∧ (2 ^ n - 1) % pk.1 ^ j < n % pk.1 ^ j)) →
    (∃ j : ℕ, 1 ≤ j ∧ j ≠ (if 3 ∣ n then padicValNat 7 n + 1 else 1) ∧
      (2 ^ n - 1) % 7 ^ j < n % 7 ^ j) ∨
    (∃ p i j : ℕ, p.Prime ∧ 1 ≤ i ∧ i < j ∧
      (2 ^ n - 1) % p ^ i < n % p ^ i ∧ (2 ^ n - 1) % p ^ j < n % p ^ j)

/-- Base-5 automatic-borrow regime (`(n % 42 = 1 ∨ n % 42 = 7)` with an automatic base-5 borrow
at `i₀ = 1`, covering 12/420 of all integers): every surviving `n > 20000` needs only ONE
additional base-5 borrow at `j ≥ 2` (or two Kummer borrows at some prime). -/
def H3 : Prop :=
  ∀ n : ℕ, 20000 < n → (n % 42 = 1 ∨ n % 42 = 7) →
    ((n % 4 = 1 ∧ 2 ≤ n % 5) ∨ (n % 4 = 3 ∧ 3 ≤ n % 5)) →
    Squarefree ((2 ^ n - 1) / Nat.gcd (2 ^ n - 1) n) →
    ¬ (364 ∣ n) → ¬ (1755 ∣ n) →
    (∀ p d : ℕ, p.Prime → p % 2 = 1 → ¬ (p ∣ d) → d ∣ n → p ∣ 2 ^ d - 1 →
      (n / p ^ padicValNat p n) % p ^ 2 ≤
        p * ((((2 ^ d - 1) / p) * ((n / p ^ padicValNat p n) / d)) % p)) →
    (∀ pk ∈ ([(3, 6), (5, 4), (7, 4), (11, 2), (13, 2),
        (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2)] : List (ℕ × ℕ)),
      ∀ i j, 1 ≤ i → i < j → j ≤ pk.2 →
        ¬ ((2 ^ n - 1) % pk.1 ^ i < n % pk.1 ^ i ∧ (2 ^ n - 1) % pk.1 ^ j < n % pk.1 ^ j)) →
    (∃ j : ℕ, 2 ≤ j ∧ (2 ^ n - 1) % 5 ^ j < n % 5 ^ j) ∨
    (∃ p i j : ℕ, p.Prime ∧ 1 ≤ i ∧ i < j ∧
      (2 ^ n - 1) % p ^ i < n % p ^ i ∧ (2 ^ n - 1) % p ^ j < n % p ^ j)

/-- Ultra-sparse residual mod-420 regime (only 8/420 of residue classes, ~0.010% of all integers
after the 99.89% low-digit sieve): every surviving `n > 20000` admits a prime with two distinct
Kummer borrows. -/
def H4 : Prop :=
  ∀ n : ℕ, 20000 < n → (n % 42 = 1 ∨ n % 42 = 7) →
    ((n % 4 = 1 ∧ n % 5 ≤ 1) ∨ (n % 4 = 3 ∧ n % 5 ≤ 2)) →
    Squarefree ((2 ^ n - 1) / Nat.gcd (2 ^ n - 1) n) →
    ¬ (364 ∣ n) → ¬ (1755 ∣ n) →
    (∀ p d : ℕ, p.Prime → p % 2 = 1 → ¬ (p ∣ d) → d ∣ n → p ∣ 2 ^ d - 1 →
      (n / p ^ padicValNat p n) % p ^ 2 ≤
        p * ((((2 ^ d - 1) / p) * ((n / p ^ padicValNat p n) / d)) % p)) →
    (∀ pk ∈ ([(3, 6), (5, 4), (7, 4), (11, 2), (13, 2),
        (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2)] : List (ℕ × ℕ)),
      ∀ i j, 1 ≤ i → i < j → j ≤ pk.2 →
        ¬ ((2 ^ n - 1) % pk.1 ^ i < n % pk.1 ^ i ∧ (2 ^ n - 1) % pk.1 ^ j < n % pk.1 ^ j)) →
    ∃ p i j : ℕ, p.Prime ∧ 1 ≤ i ∧ i < j ∧
      (2 ^ n - 1) % p ^ i < n % p ^ i ∧ (2 ^ n - 1) % p ^ j < n % p ^ j

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a245569.main := by
  intro h₁ h₂ h₃ h₄
  refine (Set.finite_le_nat 57).subset ?_
  intro n hn
  by_contra hgt57
  simp only [Set.mem_ofPred_eq, not_le] at hgt57
  by_cases h20000 : n ≤ 20000
  · exact no_term_in_range_20000 hgt57 h20000 hn
  have hgt : 20000 < n := by omega
  have h1 : 1 ≤ n := by omega
  have hsq : Squarefree ((2 ^ n - 1) / Nat.gcd (2 ^ n - 1) n) :=
    squarefree_mersenne_div_gcd h1 hn
  by_cases h364 : 364 ∣ n
  · exact not_isTerm_of_dvd_364 h1 h364 hn
  by_cases h1755 : 1755 ∣ n
  · exact not_isTerm_of_dvd_1755 h1 h1755 hn
  have hlte : ∀ p d : ℕ, p.Prime → p % 2 = 1 → ¬ (p ∣ d) → d ∣ n → p ∣ 2 ^ d - 1 →
      (n / p ^ padicValNat p n) % p ^ 2 ≤
        p * ((((2 ^ d - 1) / p) * ((n / p ^ padicValNat p n) / d)) % p) := by
    intro p d hp hpodd hndvd hd hbase
    by_contra hlt
    exact elim_general_odd_prime_lte_fractal h1 hp hpodd hndvd hd hbase (by omega) hn
  by_cases hlow : ∀ pk ∈ ([(3, 6), (5, 4), (7, 4), (11, 2), (13, 2),
        (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2)] : List (ℕ × ℕ)),
      ∀ i j, 1 ≤ i → i < j → j ≤ pk.2 →
        ¬ ((2 ^ n - 1) % pk.1 ^ i < n % pk.1 ^ i ∧ (2 ^ n - 1) % pk.1 ^ j < n % pk.1 ^ j)
  · by_cases hc1 : 2 ∣ n ∨ n % 6 = 5
    · rcases h₁ n hgt hc1 hsq h364 h1755 hlte hlow with
        ⟨j, hj1, hjne, hbj⟩ | ⟨p, i, j, hp, hi, hij, hbi, hbj⟩
      · have hbi : (2 ^ n - 1) % 3 ^ (if 2 ∣ n then padicValNat 3 n + 1 else 1) <
            n % 3 ^ (if 2 ∣ n then padicValNat 3 n + 1 else 1) := by
          split_ifs with he
          · exact auto_borrow_three_of_even h1 he
          · rcases hc1 with he' | h5
            · exact absurd he' he
            · exact auto_borrow_three_of_mod_six_eq_five h5
        have hi1 : 1 ≤ (if 2 ∣ n then padicValNat 3 n + 1 else 1) := by split_ifs <;> omega
        rcases lt_or_gt_of_ne hjne with hlt | hgt'
        · exact not_isTerm_of_two_borrows h1 (by decide : Nat.Prime 3) hj1 hlt hbj hbi hn
        · exact not_isTerm_of_two_borrows h1 (by decide : Nat.Prime 3) hi1 hgt' hbi hbj hn
      · exact not_isTerm_of_two_borrows h1 hp hi hij hbi hbj hn
    · by_cases hc2 : n % 6 = 3 ∨ (n % 6 = 1 ∧ 2 ≤ n % 7)
      · rcases h₂ n hgt hc2 hsq h364 h1755 hlte hlow with
          ⟨j, hj1, hjne, hbj⟩ | ⟨p, i, j, hp, hi, hij, hbi, hbj⟩
        · have hbi : (2 ^ n - 1) % 7 ^ (if 3 ∣ n then padicValNat 7 n + 1 else 1) <
              n % 7 ^ (if 3 ∣ n then padicValNat 7 n + 1 else 1) := by
            split_ifs with h3
            · exact auto_borrow_seven_of_dvd_three h1 h3
            · rcases hc2 with hmod3 | ⟨hmod1, hmod7⟩
              · exact absurd ⟨n / 3, by omega⟩ h3
              · exact auto_borrow_seven_of_mod_six_eq_one hmod1 hmod7
          have hi1 : 1 ≤ (if 3 ∣ n then padicValNat 7 n + 1 else 1) := by split_ifs <;> omega
          rcases lt_or_gt_of_ne hjne with hlt | hgt'
          · exact not_isTerm_of_two_borrows h1 (by decide : Nat.Prime 7) hj1 hlt hbj hbi hn
          · exact not_isTerm_of_two_borrows h1 (by decide : Nat.Prime 7) hi1 hgt' hbi hbj hn
        · exact not_isTerm_of_two_borrows h1 hp hi hij hbi hbj hn
      · have hc42 : n % 42 = 1 ∨ n % 42 = 7 := by
          have hneven : ¬ (2 ∣ n) := fun h => hc1 (Or.inl h)
          have hodd : n % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one n with h0 | h1'
            · exact absurd (Nat.dvd_of_mod_eq_zero h0) hneven
            · exact h1'
          have hn6 : n % 6 = 1 := by omega
          have hn7 : n % 7 = 0 ∨ n % 7 = 1 := by omega
          rcases hn7 with h0 | h1'
          · right; omega
          · left; omega
        by_cases hc3 : (n % 4 = 1 ∧ 2 ≤ n % 5) ∨ (n % 4 = 3 ∧ 3 ≤ n % 5)
        · rcases h₃ n hgt hc42 hc3 hsq h364 h1755 hlte hlow with
            ⟨j, hj2, hbj⟩ | ⟨p, i, j, hp, hi, hij, hbi, hbj⟩
          · have hbi := auto_borrow_five_of_mod_twenty hc3
            exact not_isTerm_of_two_borrows h1 (by decide : Nat.Prime 5) (by decide) (by omega) hbi hbj hn
          · exact not_isTerm_of_two_borrows h1 hp hi hij hbi hbj hn
        · have hc4 : (n % 4 = 1 ∧ n % 5 ≤ 1) ∨ (n % 4 = 3 ∧ n % 5 ≤ 2) := by
            have hodd : n % 2 = 1 := by rcases hc42 with h | h <;> omega
            have h4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
            rcases h4 with h1' | h3'
            · left; exact ⟨h1', by omega⟩
            · right; exact ⟨h3', by omega⟩
          obtain ⟨p, i, j, hp, hi, hij, hbi, hbj⟩ := h₄ n hgt hc42 hc4 hsq h364 h1755 hlte hlow
          exact not_isTerm_of_two_borrows h1 hp hi hij hbi hbj hn
  · exact not_isTerm_of_low_digit_fail h1 hlow hn

end OMA.R_oeis_a245569_R1
