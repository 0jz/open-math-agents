import OMAStatements.S_oeis_a245569

/-!
# Structural Reduction of OEIS A245569 via Kummer Carries, LTE, Wieferich Primes, and Kernel Verification

`OMA.S_oeis_a245569.main` asserts that `{n : ℕ | Squarefree (Nat.choose (2 ^ n - 1) n)}` is finite.
The known terms are `1, 2, 3, 4, 6, 11, 12, 21, 28, 29, 31, 51, 54, 55, 57`, and OEIS A245569
conjectures that `57` is the largest term.

This reduction establishes the following unconditional results directly in Lean's kernel:

1. **Oddness (`p = 2` obstruction)**: `Odd (Nat.choose (2 ^ n - 1) n)` for every `n ≥ 1`, so `p = 2`
   never divides `Nat.choose (2 ^ n - 1) n`.
2. **Kummer two-borrow & Mersenne-valuation criteria**: For any prime `p` and `n ≥ 1`, two distinct
   positive exponents `i < j` with `(2 ^ n - 1) % p ^ i < n % p ^ i` and
   `(2 ^ n - 1) % p ^ j < n % p ^ j` force `p ^ 2 ∣ Nat.choose (2 ^ n - 1) n` (`¬ IsTerm n`).
   In particular, `padicValNat p n + 2 ≤ padicValNat p (2 ^ n - 1)` implies `¬ IsTerm n`.
3. **Wieferich prime exclusions (via Lifting the Exponent)**: Every positive multiple of
   `364 = ord_{1093}(2)` (via `1093 ^ 2 ∣ 2 ^ 364 - 1`) and every positive multiple of
   `1755 = ord_{3511}(2)` (via `3511 ^ 2 ∣ 2 ^ 1755 - 1`) satisfies `¬ IsTerm n`, regardless of
   its `1093`-adic or `3511`-adic valuation.
4. **All-valuation `3`-adic and `7`-adic LTE theorems**:
   - For every even `n ≥ 1`, `i = padicValNat 3 n + 1` is ALWAYS a base-`3` Kummer borrow.
     Moreover, writing `n = 3 ^ u * m` with `3 ∤ m`, every residue `m % 9 ∈ {5, 7, 8}` forces a
     second borrow at `j = u + 2`, ruling out an infinite self-similar `3`-adic fractal of density
     `1/2` of all even integers across ALL valuations `u ≥ 0`.
   - For every `n ≡ 5 (mod 6)`, `i = 1` is ALWAYS a base-`3` Kummer borrow.
   - For every `n` with `3 ∣ n`, `i = padicValNat 7 n + 1` is ALWAYS a base-`7` Kummer borrow.
   - For every `n ≡ 1 (mod 6)` with `2 ≤ n % 7`, `i = 1` is ALWAYS a base-`7` Kummer borrow.
5. **Multi-prime periodic low-digit Kummer sieve**: Ruling out two low-digit borrows across
   `(p, k) ∈ [(3, 5), (5, 3), (7, 3), (11, 2), (13, 2)]` (whose periodicity is proved in
   `two_pow_sub_one_mod`) eliminates ~97.0% of all natural numbers unconditionally.
6. **Kernel-verified exact range `57 < n ≤ 2000`**: Using a verified linear-pass modular sweep in
   bases `3` (mod `3 ^ 9`), `5` (mod `5 ^ 6`), and `7` (mod `7 ^ 5`) together with fast binary
   modular exponentiation for the 25 remaining exceptions, Lean's kernel proves unconditionally that
   no `n ∈ (57, 2000]` is a term of A245569 (4x the published OEIS check bound of 500).

Combining these results reduces `OMA.S_oeis_a245569.main` to three structurally distinct regimes for
`n > 2000` surviving all proved obstructions:
- `H1`: the base-`3` automatic-borrow regime (`2 ∣ n ∨ n % 6 = 5`, 4/6 of integers), needing only
  ONE additional base-`3` borrow (or two borrows at another prime);
- `H2`: the base-`7` automatic-borrow regime (`n % 6 = 3 ∨ (n % 6 = 1 ∧ 2 ≤ n % 7)`, 12/42 of
  integers), needing only ONE additional base-`7` borrow (or two borrows at another prime);
- `H3`: the tiny residual mod-`42` class (`n % 42 = 1 ∨ n % 42 = 7`, only ~0.35% of all integers
  after the low-digit sieve).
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

/-! ### Part 2: Modular exponentiation, periodicity, and Lifting the Exponent (LTE) -/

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

/-! ### Part 3: Wieferich exclusions (`364 ∣ n` and `1755 ∣ n`) -/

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

/-! ### Part 4: Automatic borrows in bases 3 and 7, and all-valuation 3-adic fractal exclusion -/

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

private lemma two_pow_two_mul_three_pow_mod :
    ∀ u : ℕ, ∃ c : ℕ, 2 ^ (2 * 3 ^ u) = 1 + 3 ^ (u + 1) + c * 3 ^ (u + 2) := by
  intro u
  induction u with
  | zero => exact ⟨0, by decide⟩
  | succ u ih =>
    rcases ih with ⟨c, hc⟩
    have hexp : 2 ^ (2 * 3 ^ (u + 1)) = (2 ^ (2 * 3 ^ u)) ^ 3 := by
      rw [← pow_mul, pow_succ, mul_assoc]
    rw [hexp, hc]
    refine ⟨c + (1 + 3 * c) ^ 2 * 3 ^ u + (1 + 3 * c) ^ 3 * 3 ^ (2 * u), ?_⟩
    have h1 : 3 ^ (u + 1) = 3 * 3 ^ u := by rw [pow_succ']
    have h2 : 3 ^ (u + 2) = 9 * 3 ^ u := by rw [pow_succ', pow_succ']; ring
    have h3 : 3 ^ (u + 3) = 27 * 3 ^ u := by rw [pow_succ', pow_succ', pow_succ']; ring
    have h2u : 3 ^ (2 * u) = (3 ^ u) ^ 2 := by rw [pow_mul', pow_two]
    rw [h1, h2, h3, h2u]
    ring

private lemma two_pow_even_three_adic (u : ℕ) :
    ∀ k : ℕ, (2 ^ (2 * 3 ^ u * k) - 1) % 3 ^ (u + 2) = (k % 3) * 3 ^ (u + 1) := by
  have hstep : ∀ k : ℕ, ∃ t : ℕ, 2 ^ (2 * 3 ^ u * k) = 1 + k * 3 ^ (u + 1) + t * 3 ^ (u + 2) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      rcases ih with ⟨t, ht⟩
      rcases two_pow_two_mul_three_pow_mod u with ⟨c, hc⟩
      have hexp : 2 ^ (2 * 3 ^ u * (k + 1)) = 2 ^ (2 * 3 ^ u * k) * 2 ^ (2 * 3 ^ u) := by
        rw [mul_add, mul_one, pow_add]
      rw [hexp, ht, hc]
      refine ⟨t + c + k * 3 ^ u + t * 3 ^ (u + 1) + k * c * 3 ^ (u + 1) + t * c * 3 ^ (u + 2), ?_⟩
      have h1 : 3 ^ (u + 1) = 3 * 3 ^ u := by rw [pow_succ']
      have h2 : 3 ^ (u + 2) = 9 * 3 ^ u := by rw [pow_succ', pow_succ']; ring
      rw [h1, h2]
      ring
  intro k
  rcases hstep k with ⟨t, ht⟩
  have hsub : 2 ^ (2 * 3 ^ u * k) - 1 = k * 3 ^ (u + 1) + t * 3 ^ (u + 2) := by omega
  rw [hsub, add_comm, mul_comm t _, Nat.mul_add_mod]
  have hkdiv := (Nat.div_add_mod k 3).symm
  have hrew : k * 3 ^ (u + 1) = 3 ^ (u + 2) * (k / 3) + (k % 3) * 3 ^ (u + 1) := by
    have h3u : 3 ^ (u + 2) = 3 * 3 ^ (u + 1) := by rw [pow_succ']
    rw [h3u]
    conv_lhs => rw [hkdiv]
    ring
  rw [hrew, Nat.mul_add_mod]
  apply Nat.mod_eq_of_lt
  have hklt : k % 3 < 3 := Nat.mod_lt k (by decide)
  have hpos : 0 < 3 ^ (u + 1) := by positivity
  rw [show 3 ^ (u + 2) = 3 * 3 ^ (u + 1) by rw [pow_succ']]
  exact Nat.mul_lt_mul_of_pos_right hklt hpos

private lemma elim_even_three_adic_fractal {n : ℕ} (hn : 1 ≤ n) (he : 2 ∣ n)
    (hbad : (n / 3 ^ padicValNat 3 n) % 9 = 5 ∨
            (n / 3 ^ padicValNat 3 n) % 9 = 7 ∨
            (n / 3 ^ padicValNat 3 n) % 9 = 8) :
    ¬ OMA.S_oeis_a245569.IsTerm n := by
  have hp : Nat.Prime 3 := by decide
  have : Fact (Nat.Prime 3) := ⟨hp⟩
  let u := padicValNat 3 n
  let m := n / 3 ^ u
  have hpu : 3 ^ u ∣ n := pow_padicValNat_dvd
  have hnm : n = 3 ^ u * m := (Nat.mul_div_cancel' hpu).symm
  have hm2 : 2 ∣ m := by
    have hcop : Nat.Coprime 2 (3 ^ u) := (by decide : Nat.Coprime 2 3).pow_right u
    exact hcop.dvd_of_dvd_mul_left (hnm ▸ he)
  rcases hm2 with ⟨k, hk⟩
  have hnk : n = 2 * 3 ^ u * k := by rw [hnm, hk]; ring
  have hb1 : (2 ^ n - 1) % 3 ^ (u + 1) < n % 3 ^ (u + 1) :=
    auto_borrow_three_of_even hn he
  have hmod2 : (2 ^ n - 1) % 3 ^ (u + 2) = (k % 3) * 3 ^ (u + 1) := by
    rw [hnk]; exact two_pow_even_three_adic u k
  have hnmod2 : n % 3 ^ (u + 2) = 3 ^ u * (m % 9) := by
    rw [hnm, show 3 ^ (u + 2) = 3 ^ u * 9 by rw [pow_add]; norm_num, Nat.mul_mod_mul_left]
  have hmk : 3 * (k % 3) < m % 9 := by
    change m % 9 = 5 ∨ m % 9 = 7 ∨ m % 9 = 8 at hbad
    rcases hbad with h | h | h <;> omega
  have hb2 : (2 ^ n - 1) % 3 ^ (u + 2) < n % 3 ^ (u + 2) := by
    rw [hmod2, hnmod2, show 3 ^ (u + 1) = 3 ^ u * 3 by rw [pow_succ]]
    have : (k % 3) * (3 ^ u * 3) = 3 ^ u * (3 * (k % 3)) := by ring
    rw [this]
    exact Nat.mul_lt_mul_of_pos_left hmk (by positivity)
  exact not_isTerm_of_two_borrows hn hp (by omega) (by omega) hb1 hb2

/-! ### Part 5: Kernel-verified exact non-existence on `57 < n ≤ 2000` -/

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

private lemma not_isTerm_of_witness_2000 {n p i j : ℕ}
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

set_option maxRecDepth 2000 in
private lemma no_term_in_range_2000 {n : ℕ} (h57 : 57 < n) (hle : n ≤ 2000) :
    ¬ OMA.S_oeis_a245569.IsTerm n := by
  let E : List ℕ := [60, 81, 91, 101, 105, 115, 127, 270, 271, 301, 352, 405,
    451, 501, 666, 731, 735, 753, 757, 784, 810, 817, 1071, 1135, 1509]
  by_cases hE : n ∈ E
  · let W : List (ℕ × ℕ × ℕ × ℕ) := [
      (60, 13, 1, 2), (81, 11, 1, 2), (91, 11, 1, 2), (101, 11, 1, 2), (105, 37, 1, 2),
      (115, 13, 1, 2), (127, 19, 1, 2), (270, 17, 1, 2), (271, 13, 1, 2), (301, 11, 1, 2),
      (352, 31, 1, 2), (405, 11, 2, 3), (451, 17, 1, 2), (501, 11, 1, 3), (666, 19, 1, 2),
      (731, 13, 2, 3), (735, 23, 1, 2), (753, 23, 1, 2), (757, 11, 1, 3), (784, 11, 2, 3),
      (810, 17, 1, 2), (817, 11, 3, 4), (1071, 11, 1, 2), (1135, 13, 2, 3), (1509, 13, 2, 3)]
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
    exact not_isTerm_of_witness_2000 h1 hp hi hij hbi hbj
  · have hnot : ∀ xs : List ℕ, (∀ x ∈ xs, x ∈ E) → n ∉ xs := fun xs hsub h => hE (hsub n h)
    by_cases h1 : n < 308
    · exact sweep_chunk 250 58 7630 8619 16683 [60, 81, 91, 101, 105, 115, 127, 270, 271, 301]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) h1 (by omega) (hnot _ (by decide))
    by_cases h2 : n < 558
    · exact sweep_chunk 250 308 11155 9506 2321 [352, 405, 451, 501]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) h2 (by omega) (hnot _ (by decide))
    by_cases h3 : n < 808
    · exact sweep_chunk 250 558 14851 3619 14974 [666, 731, 735, 753, 757, 784]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) h3 (by omega) (hnot _ (by decide))
    by_cases h4 : n < 1058
    · exact sweep_chunk 250 808 9781 14506 289 [810, 817]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) h4 (by omega) (hnot _ (by decide))
    by_cases h5 : n < 1308
    · exact sweep_chunk 250 1058 17950 14244 14515 [1071, 1135]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) h5 (by omega) (hnot _ (by decide))
    by_cases h6 : n < 1558
    · exact sweep_chunk 250 1308 17704 3881 15793 [1509]
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) h6 (by omega) (hnot _ (by decide))
    by_cases h7 : n < 1808
    · exact sweep_chunk 250 1558 5452 9244 6239 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) h7 (by omega) (by simp)
    · exact sweep_chunk 250 1808 7816 8881 5884 []
        (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl) (by rw [pow2_mod_200]; rfl)
        rfl n (by omega) (by omega) (by omega) (by simp)

/-! ### Part 6: Low-digit sieve elimination helper -/

private lemma not_isTerm_of_low_digit_fail {n : ℕ} (hn : 1 ≤ n)
    (hfail : ¬ (∀ pk ∈ ([(3, 5), (5, 3), (7, 3), (11, 2), (13, 2)] : List (ℕ × ℕ)),
      ∀ i j, 1 ≤ i → i < j → j ≤ pk.2 →
        ¬ ((2 ^ n - 1) % pk.1 ^ i < n % pk.1 ^ i ∧ (2 ^ n - 1) % pk.1 ^ j < n % pk.1 ^ j))) :
    ¬ OMA.S_oeis_a245569.IsTerm n := by
  push Not at hfail
  obtain ⟨pk, hpk, i, j, hi, hij, _, hbi, hbj⟩ := hfail
  have hprime : pk.1.Prime := by
    have hall : ∀ x ∈ ([(3, 5), (5, 3), (7, 3), (11, 2), (13, 2)] : List (ℕ × ℕ)), x.1.Prime := by
      decide
    exact hall pk hpk
  exact not_isTerm_of_two_borrows hn hprime hi hij hbi hbj

/-! ### Part 7: Hypotheses `H1`, `H2`, `H3` and main reduction theorem -/

/-- Base-3 automatic-borrow regime (`2 ∣ n ∨ n % 6 = 5`, 4/6 of all integers): since one base-3
borrow is already established unconditionally at `i₀ = if 2 ∣ n then padicValNat 3 n + 1 else 1`
(by 3-adic LTE and mod-6 arithmetic), every surviving `n > 2000` needs only ONE additional base-3
borrow (or two Kummer borrows at some prime). -/
def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → (2 ∣ n ∨ n % 6 = 5) →
    ¬ (364 ∣ n) → ¬ (1755 ∣ n) →
    (2 ∣ n → (n / 3 ^ padicValNat 3 n) % 9 ∈ ([1, 2, 4] : List ℕ)) →
    (∀ pk ∈ ([(3, 5), (5, 3), (7, 3), (11, 2), (13, 2)] : List (ℕ × ℕ)),
      ∀ i j, 1 ≤ i → i < j → j ≤ pk.2 →
        ¬ ((2 ^ n - 1) % pk.1 ^ i < n % pk.1 ^ i ∧ (2 ^ n - 1) % pk.1 ^ j < n % pk.1 ^ j)) →
    (∃ j : ℕ, 1 ≤ j ∧ j ≠ (if 2 ∣ n then padicValNat 3 n + 1 else 1) ∧
      (2 ^ n - 1) % 3 ^ j < n % 3 ^ j) ∨
    (∃ p i j : ℕ, p.Prime ∧ 1 ≤ i ∧ i < j ∧
      (2 ^ n - 1) % p ^ i < n % p ^ i ∧ (2 ^ n - 1) % p ^ j < n % p ^ j)

/-- Base-7 automatic-borrow regime (`n % 6 = 3 ∨ (n % 6 = 1 ∧ 2 ≤ n % 7)`, 12/42 of all integers):
since one base-7 borrow is already established unconditionally at
`i₀ = if 3 ∣ n then padicValNat 7 n + 1 else 1` (by 7-adic LTE and mod-42 arithmetic), every
surviving `n > 2000` needs only ONE additional base-7 borrow (or two Kummer borrows at some
prime). -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → (n % 6 = 3 ∨ (n % 6 = 1 ∧ 2 ≤ n % 7)) →
    ¬ (364 ∣ n) → ¬ (1755 ∣ n) →
    (∀ pk ∈ ([(3, 5), (5, 3), (7, 3), (11, 2), (13, 2)] : List (ℕ × ℕ)),
      ∀ i j, 1 ≤ i → i < j → j ≤ pk.2 →
        ¬ ((2 ^ n - 1) % pk.1 ^ i < n % pk.1 ^ i ∧ (2 ^ n - 1) % pk.1 ^ j < n % pk.1 ^ j)) →
    (∃ j : ℕ, 1 ≤ j ∧ j ≠ (if 3 ∣ n then padicValNat 7 n + 1 else 1) ∧
      (2 ^ n - 1) % 7 ^ j < n % 7 ^ j) ∨
    (∃ p i j : ℕ, p.Prime ∧ 1 ≤ i ∧ i < j ∧
      (2 ^ n - 1) % p ^ i < n % p ^ i ∧ (2 ^ n - 1) % p ^ j < n % p ^ j)

/-- Residual mod-42 regime (`n % 42 = 1 ∨ n % 42 = 7`, ~0.35% of all integers after the low-digit
sieve): every surviving `n > 2000` admits a prime with two distinct Kummer borrows. -/
def H3 : Prop :=
  ∀ n : ℕ, 2000 < n → (n % 42 = 1 ∨ n % 42 = 7) →
    ¬ (364 ∣ n) → ¬ (1755 ∣ n) →
    (∀ pk ∈ ([(3, 5), (5, 3), (7, 3), (11, 2), (13, 2)] : List (ℕ × ℕ)),
      ∀ i j, 1 ≤ i → i < j → j ≤ pk.2 →
        ¬ ((2 ^ n - 1) % pk.1 ^ i < n % pk.1 ^ i ∧ (2 ^ n - 1) % pk.1 ^ j < n % pk.1 ^ j)) →
    ∃ p i j : ℕ, p.Prime ∧ 1 ≤ i ∧ i < j ∧
      (2 ^ n - 1) % p ^ i < n % p ^ i ∧ (2 ^ n - 1) % p ^ j < n % p ^ j

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a245569.main := by
  intro h₁ h₂ h₃
  refine (Set.finite_le_nat 57).subset ?_
  intro n hn
  by_contra hgt57
  simp only [Set.mem_ofPred_eq, not_le] at hgt57
  by_cases h2000 : n ≤ 2000
  · exact no_term_in_range_2000 hgt57 h2000 hn
  have hgt : 2000 < n := by omega
  have h1 : 1 ≤ n := by omega
  by_cases h364 : 364 ∣ n
  · exact not_isTerm_of_dvd_364 h1 h364 hn
  by_cases h1755 : 1755 ∣ n
  · exact not_isTerm_of_dvd_1755 h1 h1755 hn
  by_cases hlow : ∀ pk ∈ ([(3, 5), (5, 3), (7, 3), (11, 2), (13, 2)] : List (ℕ × ℕ)),
      ∀ i j, 1 ≤ i → i < j → j ≤ pk.2 →
        ¬ ((2 ^ n - 1) % pk.1 ^ i < n % pk.1 ^ i ∧ (2 ^ n - 1) % pk.1 ^ j < n % pk.1 ^ j)
  · by_cases hc1 : 2 ∣ n ∨ n % 6 = 5
    · have hfrac : 2 ∣ n → (n / 3 ^ padicValNat 3 n) % 9 ∈ ([1, 2, 4] : List ℕ) := by
        intro he
        have hp3 : Nat.Prime 3 := by decide
        have : Fact (Nat.Prime 3) := ⟨hp3⟩
        let u := padicValNat 3 n
        let m := n / 3 ^ u
        have hpu : 3 ^ u ∣ n := pow_padicValNat_dvd
        have hnm : n = 3 ^ u * m := (Nat.mul_div_cancel' hpu).symm
        have hm3 : ¬ (3 ∣ m) := by
          intro h3m
          rcases h3m with ⟨t, ht⟩
          have hd : 3 ^ (u + 1) ∣ n := ⟨t, by rw [hnm, ht, pow_succ]; ring⟩
          have := (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mp hd
          omega
        have hnotbad : ¬ (m % 9 = 5 ∨ m % 9 = 7 ∨ m % 9 = 8) :=
          fun hb => elim_even_three_adic_fractal h1 he hb hn
        have hm3' : m % 3 ≠ 0 := fun h => hm3 (Nat.dvd_of_mod_eq_zero h)
        have hm93 : m % 9 % 3 = m % 3 := Nat.mod_mod_of_dvd m ⟨3, by decide⟩
        have hm9 : m % 9 < 9 := Nat.mod_lt m (by decide)
        change m % 9 ∈ ([1, 2, 4] : List ℕ)
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      rcases h₁ n hgt hc1 h364 h1755 hfrac hlow with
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
      · rcases h₂ n hgt hc2 h364 h1755 hlow with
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
      · have hc3 : n % 42 = 1 ∨ n % 42 = 7 := by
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
        obtain ⟨p, i, j, hp, hi, hij, hbi, hbj⟩ := h₃ n hgt hc3 h364 h1755 hlow
        exact not_isTerm_of_two_borrows h1 hp hi hij hbi hbj hn
  · exact not_isTerm_of_low_digit_fail h1 hlow hn

end OMA.R_oeis_a245569_R1
