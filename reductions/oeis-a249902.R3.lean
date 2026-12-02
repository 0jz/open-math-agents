import OMAStatements.S_oeis_a249902

/-!
# A249902: verified finite range and a stronger periodic sieve for the tail

The finite check uses proper factors and base-2 Fermat witnesses through k = 12000.
OEIS A319036 reports a larger computational range for the neighboring primes.

The modulus 6046539385975627 is the product of 7, 11, 31, 43, 71, 211, 17, 23,
89 and 113. The combined test on the two neighbors uses 9 rather than 3, so
its period is 9240 even when an individual neighbor's residue has twice the
period. The primes 47, 59, 127, 233 and 2089 yield further exclusions at separate
periods. The primes 137, 223, 283 and 431 give further exclusions in both
branches. The prime 251 excludes one lift modulo 125 in the first branch,
and 131 and 601 give additional exclusions in the second branch.
The factor 3761 excludes the first-branch class k = 1540 modulo 1880.
This covers p = k+1 = 2704981, a probable-prime entry of OEIS A028491.

There is also an index-dependent condition on the repunit itself. If the
length p = k+1 and the repunit R are prime, 3 has exact order p modulo R.
Thus for a = 2 and a = 5 the least residue of a^((R-1)/p) divides 3^k.
The two examples below pass the preceding periodic filters. The base-five
test excludes k = 35352 and the base-two test excludes k = 52560.

Credit: @hcx111113242
The prime-power and prime-length lemmas are adapted from R2 by @bennybuoy,
who credited R1 by @physbuzz for both arguments.
Problem source: https://oeis.org/A249902
Related bound: https://oeis.org/A319036
Ternary repunit prime lengths: https://oeis.org/A028491
Prior computational search: https://worldofnumbers.com/won219.htm
-/

namespace OMA.R_oeis_a249902_R3

open ArithmeticFunction Finset

private lemma sigma_ge (n : ℕ) (hn : 0 < n) : n ≤ sigma 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl n,hn.ne'⟩)

private lemma power_of_sigma_prime (n : ℕ) (hs : (sigma 1 n).Prime) : IsPrimePow n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk => exact (isPrimePow_nat_iff _).mpr ⟨p,k,hp,hk,rfl⟩
  | zero => exact False.elim (Nat.not_prime_zero (by simpa using hs))
  | one => exact False.elim (Nat.not_prime_one (by simpa using hs))
  | coprime a b ha hb hab _ _ =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab] at hs
    have A := sigma_ge a (by omega)
    have B := sigma_ge b (by omega)
    exact False.elim (Nat.not_prime_mul (by omega) (by omega) hs)

private lemma three_dvd (n : ℕ) (hn : 2 < n) (l : (2*n-1).Prime) (r : (2*n+1).Prime) :
    3 ∣ n := by
  have hd (x : ℕ) (hx : x.Prime) (gt : 3 < x) : ¬3 ∣ x := by
    intro div
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hx).mp div
    omega
  have nl := hd _ l (by omega)
  have nr := hd _ r (by omega)
  obtain ⟨t, ht⟩ : ∃ t, n = 3*t + n%3 := ⟨n/3, (Nat.div_add_mod n 3).symm⟩
  by_cases h : n%3 = 0
  · exact Nat.dvd_of_mod_eq_zero h
  have lim := Nat.mod_lt n (by decide : 0<3)
  rcases (by omega : n%3 = 1 ∨ n%3 = 2) with h1|h2
  · exact (nr ⟨2*t+1,by omega⟩).elim
  · exact (nl ⟨2*t+1,by omega⟩).elim

private lemma sum_gt_one (x n : ℕ) (hx : 2 ≤ x) (hn : 2 ≤ n) :
    1 < ∑ i ∈ range n, x^i := by
  have le := Finset.single_le_sum (f := fun i : ℕ => x^i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 1 < n))
  simpa using lt_of_lt_of_le (by simpa using (show 1 < x by omega) : 1 < x^1) le

private lemma prime_length (k : ℕ) (hk : 1 ≤ k) (hs : (sigma 1 (3^k)).Prime) : (k+1).Prime := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)] at hs
  by_contra no
  let a := (k+1).minFac
  let b := (k+1)/a
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hab : a*b = k+1 := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hb : 2 ≤ b := ha.two_le.trans (Nat.minFac_le_div (by omega) no)
  have A := geom_sum_mul_add (2 : ℕ) a
  have C := geom_sum_mul_add (2 : ℕ) (k+1)
  have B := geom_sum_mul_of_one_le (x := (3:ℕ)^a) (Nat.one_le_pow _ _ (by decide)) b
  change (∑ i ∈ range a, 3^i) * 2 + 1 = 3^a at A
  change (∑ i ∈ range (k+1), 3^i) * 2 + 1 = 3^(k+1) at C
  rw [← pow_mul,hab,← A,← C] at B
  simp only [Nat.add_sub_cancel] at B
  have fac : (∑ i ∈ range (k+1), 3^i) =
      (∑ i ∈ range a, 3^i)*(∑ j ∈ range b, (3^a)^j) := by
    rw [A] at B
    nlinarith only [B]
  have pgt : 2 ≤ 3^a := (by decide : 2 ≤ 3).trans (Nat.le_self_pow ha.ne_zero _)
  rw [fac] at hs
  exact Nat.not_prime_mul (by have := sum_gt_one 3 a (by decide) ha.two_le; omega)
    (by have := sum_gt_one (3^a) b pgt hb; omega) hs

private lemma root_shape (n : ℕ) (hn : 2 < n) (l : (2*n-1).Prime) (r : (2*n+1).Prime)
    (s : (sigma 1 n).Prime) : ∃ k : ℕ, 0 < k ∧ n = 3^k ∧ (k+1).Prime := by
  obtain ⟨p,k,hp,hk,eq⟩ := (isPrimePow_nat_iff _).mp (power_of_sigma_prime n s)
  have d := three_dvd n hn l r
  rw [← eq] at d
  have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
    ((by decide : Nat.Prime 3).dvd_of_dvd_pow d)
  subst p
  exact ⟨k,hk,eq.symm,prime_length k hk (eq.symm ▸ s)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem no_triple_through_12000 (k : ℕ) (h₃ : 3 ≤ k) (hlim : k ≤ 12000)
    (hlen : (k + 1).Prime) :
    ¬ ((2 * 3 ^ k - 1).Prime ∧ (2 * 3 ^ k + 1).Prime ∧ ((3 ^ (k + 1) - 1) / 2).Prime) := by
  let powerResidue (base m : ℕ) (fuel e : ℕ) : ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m)
      (fun _ lower e =>
        if e = 0 then 1 % m else
          let r := lower (e / 2)
          (r * r % m * (if e % 2 = 0 then 1 else base)) % m)
      fuel e
  have powerResidue_eq (base m fuel e : ℕ) (he : e < 2 ^ fuel) :
      powerResidue base m fuel e = base ^ e % m := by
    induction fuel generalizing e with
    | zero =>
      have : e = 0 := by simpa using he
      simp [this, powerResidue]
    | succ f ih =>
      by_cases h0 : e = 0
      · simp [h0, powerResidue]
      have hdiv : e / 2 < 2 ^ f := by
        rw [pow_succ] at he
        omega
      have hstep : base ^ e = (base ^ (e / 2) * base ^ (e / 2)) *
          (if e % 2 = 0 then 1 else base) := by
        calc
          base ^ e = (base ^ (e / 2)) ^ 2 * base ^ (e % 2) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
          _ = _ := by
            rw [pow_two]
            have h : e % 2 = 0 ∨ e % 2 = 1 := by omega
            rcases h with h | h <;> simp [h]
      change (if e = 0 then 1 % m else
        let r := powerResidue base m f (e / 2)
        (r * r % m * (if e % 2 = 0 then 1 else base)) % m) = _
      rw [if_neg h0, ih (e / 2) hdiv, hstep]
      simp only [Nat.mul_mod_mod, Nat.mod_mul_mod]
  let properFactor (d n : ℕ) : Prop := 1 < d ∧ d < n ∧ n % d = 0
  letI : ∀ d n : ℕ, Decidable (properFactor d n) := fun d n =>
    inferInstanceAs (Decidable (1 < d ∧ d < n ∧ n % d = 0))
  have not_prime_of_factor {d n : ℕ} (h : properFactor d n) : ¬ n.Prime := by
    rintro hp
    obtain ⟨h₁, h₂, h₃⟩ := h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h₃) with h | h <;> omega
  have not_prime_of_fermat {n f : ℕ} (hn : 2 < n)
      (hf : n - 1 < 2 ^ f) (hw : powerResidue 2 n f (n - 1) ≠ 1) : ¬ n.Prime := by
    intro hp
    have hc : Nat.Coprime 2 n := Nat.coprime_comm.mp
      (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))))
    have ht := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hp] at ht
    change 2 ^ (n - 1) % n = 1 % n at ht
    rw [Nat.mod_eq_of_lt (show 1 < n by omega)] at ht
    exact hw ((powerResidue_eq _ _ _ _ hf).trans ht)
  let divisors : List ℕ :=
    [7, 11, 17, 31, 23, 43, 89, 127, 601, 113, 47, 59, 83, 137, 131, 107, 223, 257,
     353, 431, 521, 2113, 179, 251, 439, 1399, 1753, 2657, 2731, 8191, 233, 263, 283, 311,
     347, 359, 383, 479, 569, 587, 659, 683, 727, 857, 929, 953, 971, 977, 1193, 1423,
     1481, 1511, 1579, 1777, 1979, 2543, 2689, 2833, 2999, 3251, 3253, 4217, 4241,
     4457, 4567, 4651, 4657, 4663, 4871, 5441, 5569, 5737, 6007, 7079, 7433, 9281,
     9479, 9743, 12203, 16631, 18121, 24407, 27409, 27673, 28807, 34513, 43573, 43777,
     64553, 75407, 78347, 89329, 91331, 117109, 125201, 131707, 132367, 147779, 151241,
     171707, 214499, 627119, 723553, 926657]
  
  let lower (k : ℕ) : ℕ := 2 * 3 ^ k - 1
  let upper (k : ℕ) : ℕ := 2 * 3 ^ k + 1
  let repunit (k : ℕ) : ℕ := (3 ^ (k + 1) - 1) / 2
  
  let hasDivisor (k : ℕ) : Bool :=
    divisors.any fun d =>
      decide (properFactor d (lower k) ∨ properFactor d (upper k) ∨ properFactor d (repunit k))
  
  let exceptions : List ℕ := [222, 1950, 2112, 2502, 3510, 4812, 5100, 5520, 10302, 11700]
  
  let lengthHasDivisor (k : ℕ) : Bool :=
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
      67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109] : List ℕ).any
      fun d => decide (properFactor d (k + 1))
  
  let certified (k : ℕ) : Bool :=
    decide (k < 3) || lengthHasDivisor k || exceptions.contains k || hasDivisor k
  have finiteCheck : (List.range 12001).all certified = true := by decide +kernel
  have exceptionCheck {k : ℕ} (hk : k ∈ exceptions) :
      ¬ (lower k).Prime ∨ ¬ (upper k).Prime := by
    simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (not_prime_of_fermat (f := 400) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Or.inl (not_prime_of_fermat (f := 3200) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Or.inl (not_prime_of_fermat (f := 3500) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Or.inl (not_prime_of_fermat (f := 4100) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Or.inl (not_prime_of_fermat (f := 5700) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Or.inl (not_prime_of_fermat (f := 7800) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Or.inl (not_prime_of_fermat (f := 8200) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Or.inl (not_prime_of_fermat (f := 8900) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Or.inl (not_prime_of_fermat (f := 16500) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · exact Or.inl (not_prime_of_fermat (f := 18700) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rintro ⟨hl, hu, hr⟩
  have hit := List.all_eq_true.mp finiteCheck k (List.mem_range.mpr (by omega))
  simp [certified, Nat.not_lt.mpr h₃] at hit
  rcases hit with (hlenDiv | he) | hd
  · obtain ⟨d, _, hw⟩ := List.any_eq_true.mp hlenDiv
    exact not_prime_of_factor (of_decide_eq_true hw) hlen
  · exact (exceptionCheck he).elim (fun h => h hl) (fun h => h hu)
  · obtain ⟨d, _, hw⟩ := List.any_eq_true.mp hd
    rcases of_decide_eq_true hw with h | h | h
    · exact not_prime_of_factor h hl
    · exact not_prime_of_factor h hu
    · exact not_prime_of_factor h hr

/-- A prime larger than the sieve modulus is coprime to it. -/
private lemma coprime_small {n m : ℕ} (hp : n.Prime) (hm : 0 < m) (hlt : m < n) :
    n.Coprime m :=
  hp.coprime_iff_not_dvd.mpr fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hm h)

/-- Combine the two neighboring prime conditions into one periodic test. -/
private lemma wheel (k m period : ℕ) (hm : 0 < m)
    (cycle : 9 ^ period ≡ 1 [MOD m])
    (size : m < 2 * 3 ^ k - 1)
    (hl : (2 * 3 ^ k - 1).Prime) (hu : (2 * 3 ^ k + 1).Prime) :
    (4 * 9 ^ (k % period) - 1).Coprime m := by
  have per : 9 ^ k ≡ 9 ^ (k % period) [MOD m] := by
    have h := (cycle.pow (k / period)).mul_right (9 ^ (k % period))
    simpa only [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] using h
  have big (j : ℕ) : 1 ≤ 4 * 9 ^ j := by
    have := Nat.one_le_pow j 9 (by decide)
    omega
  have product : (2 * 3 ^ k - 1) * (2 * 3 ^ k + 1) = 4 * 9 ^ k - 1 := by
    have hp : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    have hs : 2 * 3 ^ k - 1 + 1 = 2 * 3 ^ k := Nat.sub_add_cancel (by omega)
    apply Nat.add_right_cancel (m := 1)
    rw [Nat.sub_add_cancel (big k), ← show (3 : ℕ) ^ 2 = 9 by decide,
      pow_right_comm 3 2 k]
    nlinarith only [congrArg (fun x : ℕ => x * (2 * 3 ^ k + 1)) hs]
  have cop : ((2 * 3 ^ k - 1) * (2 * 3 ^ k + 1)).Coprime m :=
    Nat.coprime_mul_iff_left.mpr ⟨coprime_small hl hm size, coprime_small hu hm (by omega)⟩
  rw [product] at cop
  have eq := Nat.ModEq.sub (big k) (big (k % period)) (per.mul_left 4) Nat.ModEq.rfl
  change (4 * 9 ^ k - 1) % m = (4 * 9 ^ (k % period) - 1) % m at eq
  change Nat.gcd (4 * 9 ^ k - 1) m = 1 at cop
  change Nat.gcd (4 * 9 ^ (k % period) - 1) m = 1
  rwa [Nat.gcd_comm, Nat.gcd_rec, ← eq, ← Nat.gcd_rec, Nat.gcd_comm]

private lemma avoid_residue (k m period r : ℕ) (hm : 1 < m)
    (cycle : 9 ^ period ≡ 1 [MOD m]) (factor : (4 * 9 ^ r - 1) % m = 0)
    (size : m < 2 * 3 ^ k - 1)
    (hl : (2 * 3 ^ k - 1).Prime) (hu : (2 * 3 ^ k + 1).Prime) :
    k % period ≠ r := by
  intro hk
  have hw := wheel k m period (by omega) cycle size hl hu
  rw [hk] at hw
  change Nat.gcd (4 * 9 ^ r - 1) m = 1 at hw
  rw [Nat.gcd_comm, Nat.gcd_rec, factor, Nat.gcd_zero_left] at hw
  omega

private lemma classes_mod_thirty (k : ℕ) (h : 12000 < k)
    (hl : (2 * 3 ^ k - 1).Prime) (hu : (2 * 3 ^ k + 1).Prime) (hp : (k + 1).Prime)
    (size : 2387 < 2 * 3 ^ k - 1) :
    k % 30 = 0 ∨ k % 30 = 12 := by
  have a := coprime_small hp (by decide : 0 < 30) (by omega)
  have b := wheel k 2387 30 (by decide) (by decide +kernel) size hl hu
  have c : (k % 30 + 1).Coprime 30 := by
    change Nat.gcd (k % 30 + 1) 30 = 1
    change Nat.gcd (k + 1) 30 = 1 at a
    rwa [Nat.gcd_comm, Nat.gcd_rec, Nat.mod_add_mod, ← Nat.gcd_rec, Nat.gcd_comm]
  have table : ∀ r : Fin 30, (r.val + 1).Coprime 30 →
      (4 * 9 ^ r.val - 1).Coprime 2387 → r.val = 0 ∨ r.val = 12 := by decide +kernel
  exact table ⟨k % 30, Nat.mod_lt _ (by decide)⟩ c b

private lemma twice_repunit (p : ℕ) : 2 * ((3 ^ p - 1) / 2) + 1 = 3 ^ p := by
  obtain ⟨t, ht⟩ := (show Odd ((3 : ℕ) ^ p) from (by decide : Odd (3 : ℕ)).pow)
  omega

private lemma repunit_factor_primitive {p m : ℕ} (hp : p.Prime) (hm : 2 < m)
    (hd : m ∣ (3 ^ p - 1) / 2) : IsPrimitiveRoot (3 : ZMod m) p := by
  let : Fact p.Prime := ⟨hp⟩
  have hr := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow := congrArg (fun n : ℕ => (n : ZMod m)) (twice_repunit p)
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_prime
  · simpa [hr] using hpow.symm
  · intro he
    have hzero : (2 : ZMod m) = 0 := by linear_combination he
    exact hm.not_ge (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff (ZMod m) m 2).mp hzero))

private lemma repunit_character_value_dvd (k a : ℕ) (hk : 1 ≤ k)
    (hp : (k + 1).Prime) (hr : ((3 ^ (k + 1) - 1) / 2).Prime)
    (ha : 0 < a) (hsmall : a < (3 ^ (k + 1) - 1) / 2) :
    let R := (3 ^ (k + 1) - 1) / 2
    ((a : ZMod R) ^ ((R - 1) / (k + 1))).val ∣ 3 ^ k := by
  intro R
  let : Fact R.Prime := ⟨hr⟩
  have hx : 3 ≤ (3 : ℕ) ^ k := Nat.le_self_pow (by omega : k ≠ 0) 3
  have hrep : 2 * R + 1 = (3 : ℕ) ^ (k + 1) := twice_repunit _
  have hbound : 3 ^ k < R := by rw [pow_succ] at hrep; omega
  have hord := repunit_factor_primitive hp (by omega : 2 < R) (dvd_refl R)
  have h3nz : (3 : ZMod R) ≠ 0 := by
    intro h
    have hz := hord.pow_eq_one
    simp [h] at hz
  have hdiv : k + 1 ∣ R - 1 := hord.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one h3nz
  have hanz : (a : ZMod R) ≠ 0 := fun he =>
    hsmall.not_ge (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).mp he))
  have hroot : ((a : ZMod R) ^ ((R - 1) / (k + 1))) ^ (k + 1) = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hdiv, ZMod.pow_card_sub_one_eq_one hanz]
  obtain ⟨i, hi, he⟩ := hord.eq_pow_of_pow_eq_one hroot
  have hik : i ≤ k := by omega
  have hiR := (Nat.pow_le_pow_right (by decide : 0 < 3) hik).trans_lt hbound
  rw [← he, ← Nat.cast_ofNat (R := ZMod R) (n := 3), ← Nat.cast_pow,
    ZMod.val_natCast_of_lt hiR]
  exact pow_dvd_pow 3 hik

/-- A global power of three must have the same index at every factor of R. -/
private lemma incompatible_factor_indices {p q r a E i j : ℕ}
    (hp : p.Prime) (hq : 2 < q) (hr : 2 < r)
    (hqR : q ∣ (3 ^ p - 1) / 2) (hrR : r ∣ (3 ^ p - 1) / 2)
    (hi : i < p) (hj : j < p) (hne : i ≠ j)
    (hqi : a ^ E ≡ 3 ^ i [MOD q]) (hrj : a ^ E ≡ 3 ^ j [MOD r]) :
    ¬ (a ^ E % ((3 ^ p - 1) / 2)) ∣ 3 ^ (p - 1) := by
  intro hd
  obtain ⟨t, ht, he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have htp : t < p := by have := hp.pos; omega
  have hglobal : a ^ E ≡ 3 ^ t [MOD (3 ^ p - 1) / 2] := by
    change a ^ E % _ = 3 ^ t % _
    rw [← he, Nat.mod_mod]
  have index {m n : ℕ} (hm : 2 < m) (hd : m ∣ (3 ^ p - 1) / 2) (hn : n < p)
      (hlocal : a ^ E ≡ 3 ^ n [MOD m]) : n = t := by
    apply (repunit_factor_primitive hp hm hd).pow_inj hn htp
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hlocal.symm.trans (hglobal.of_dvd hd))
  exact hne ((index hq hqR hi hqi).trans (index hr hrR hj hrj).symm)

private lemma character_at_factor {a m E e i : ℕ} (hcycle : (a : ZMod m) ^ (m - 1) = 1)
    (he : E % (m - 1) = e) (hvalue : (a : ZMod m) ^ e = 3 ^ i) :
    a ^ E ≡ 3 ^ i [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_eq_pow_mod E hcycle, he] using hvalue

/-- Each of the two local residues is a p-th root of unity. Their distinct
indices disprove the base-five divisibility in H2. -/
theorem repunit_base_five_obstruction_35352 :
    let p := 35353
    let R := (3 ^ p - 1) / 2
    ¬ (5 ^ ((R - 1) / p) % R) ∣ 3 ^ (p - 1) := by
  intro p R
  apply incompatible_factor_indices (p := p) (a := 5) (E := (R - 1) / p)
    (q := 353531) (r := 15272497) (i := 34225) (j := 18925)
  case hp => norm_num [p]
  case hqi =>
    exact character_at_factor (e := 34870) (by reduce_mod_char) (by decide +kernel) (by reduce_mod_char)
  case hrj =>
    exact character_at_factor (e := 6044880) (by reduce_mod_char) (by decide +kernel) (by reduce_mod_char)
  all_goals decide +kernel

/-- The two local indices disprove the base-two divisibility in H1. -/
theorem repunit_base_two_obstruction_52560 :
    let p := 52561
    let R := (3 ^ p - 1) / 2
    ¬ (2 ^ ((R - 1) / p) % R) ∣ 3 ^ (p - 1) := by
  intro p R
  apply incompatible_factor_indices (p := p) (a := 2) (E := (R - 1) / p)
    (q := 630733) (r := 1156343) (i := 47273) (j := 2222)
  case hp => norm_num [p]
  case hqi =>
    exact character_at_factor (e := 153504) (by reduce_mod_char) (by decide +kernel) (by reduce_mod_char)
  case hrj =>
    exact character_at_factor (e := 363748) (by reduce_mod_char) (by decide +kernel) (by reduce_mod_char)
  all_goals decide +kernel

/-- Every length above 12001 listed in OEIS A028491 on 2026-12-02 has a
proper factor in one of its two neighbors. The proof works independently
of the primality status of the listed ternary repunits. -/
theorem listed_tail_neighbor_factors :
    let certificates : List (ℕ × ℕ) :=
      [(36913, 43), (43063, 47), (49681, 23), (57917, 7), (483611, 7),
       (877843, 17), (2215303, 131), (2704981, 3761), (3598867, 17),
       (7973131, 17), (8530117, 31)]
    ∀ v ∈ certificates, 1 < v.2 ∧ v.2 < 2 * 3 ^ (v.1 - 1) - 1 ∧
      (v.2 ∣ 2 * 3 ^ (v.1 - 1) - 1 ∨ v.2 ∣ 2 * 3 ^ (v.1 - 1) + 1) := by
  intro certificates
  have table : ∀ v ∈ certificates, 12001 < v.1 ∧ 1 < v.2 ∧ v.2 ≤ 3761 ∧
      3 ^ (v.2 - 1) ≡ 1 [MOD v.2] ∧
      (2 * 3 ^ ((v.1 - 1) % (v.2 - 1)) ≡ 1 [MOD v.2] ∨
       2 * 3 ^ ((v.1 - 1) % (v.2 - 1)) + 1 ≡ 0 [MOD v.2]) := by decide +kernel
  intro ⟨p, q⟩ hv
  obtain ⟨hp, hq, hqsize, cycle, side⟩ := table _ hv
  dsimp only at hp hq hqsize cycle side ⊢
  have low : (3 : ℕ) ^ 8 ≤ 3 ^ (p - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at low
  have h := (cycle.pow ((p - 1) / (q - 1))).mul_right (3 ^ ((p - 1) % (q - 1)))
  have hpow : 3 ^ (p - 1) ≡ 3 ^ ((p - 1) % (q - 1)) [MOD q] := by
    simpa only [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] using h
  refine ⟨hq, by omega, ?_⟩
  rcases side with hl | hu
  · exact Or.inl ((Nat.modEq_iff_dvd' (by omega)).mp ((hpow.mul_left 2).trans hl).symm)
  · exact Or.inr (Nat.modEq_zero_iff_dvd.mp (((hpow.mul_left 2).add_right 1).trans hu))

/-- The tail with k congruent to 0 modulo 30 after the neighbor and repunit tests. -/
def H1 : Prop := ∀ k : ℕ, 12000 < k → k % 30 = 0 → (k + 1).Prime →
  (k + 1).Coprime 9240 → (4 * 9 ^ (k % 9240) - 1).Coprime 6046539385975627 →
  k % 23 ≠ 6 → k % 29 ≠ 11 → k % 126 ≠ 54 →
  k % 116 ≠ 44 → k % 522 ≠ 90 →
  k % 68 ≠ 58 → k % 111 ≠ 42 → k % 141 ≠ 123 → k % 43 ≠ 33 → k % 125 ≠ 40 →
  k % 1880 ≠ 1540 →
  let R := (3 ^ (k + 1) - 1) / 2
  ((2 : ZMod R) ^ ((R - 1) / (k + 1))).val ∣ 3 ^ k →
  ((5 : ZMod R) ^ ((R - 1) / (k + 1))).val ∣ 3 ^ k →
  (2 * 3 ^ k - 1).Prime → (2 * 3 ^ k + 1).Prime → ¬ ((3 ^ (k + 1) - 1) / 2).Prime

/-- The tail with k congruent to 12 modulo 30 after the neighbor and repunit tests. -/
def H2 : Prop := ∀ k : ℕ, 12000 < k → k % 30 = 12 → (k + 1).Prime →
  (k + 1).Coprime 9240 → (4 * 9 ^ (k % 9240) - 1).Coprime 6046539385975627 →
  k % 23 ≠ 6 → k % 29 ≠ 11 → k % 126 ≠ 54 →
  k % 116 ≠ 44 → k % 522 ≠ 90 → k % 65 ≠ 37 →
  k % 68 ≠ 58 → k % 111 ≠ 42 → k % 141 ≠ 123 → k % 43 ≠ 33 → k % 75 ≠ 42 →
  let R := (3 ^ (k + 1) - 1) / 2
  ((2 : ZMod R) ^ ((R - 1) / (k + 1))).val ∣ 3 ^ k →
  ((5 : ZMod R) ^ ((R - 1) / (k + 1))).val ∣ 3 ^ k →
  (2 * 3 ^ k - 1).Prime → (2 * 3 ^ k + 1).Prime → ¬ ((3 ^ (k + 1) - 1) / 2).Prime

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249902.main := by
  intro h₁ h₂
  ext n
  change (0 < n ∧ (2 * n - 1).Prime ∧ (2 * n + 1).Prime ∧ (sigma 1 n).Prime) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨pos, hl, hu, hs⟩
    by_cases hn : n ≤ 2
    · left
      by_contra e
      have : n = 1 := by omega
      subst n
      exact Nat.not_prime_one hl
    obtain ⟨k, hk, eq, hp⟩ := root_shape n (by omega) hl hu hs
    subst n
    have sum_eq : sigma 1 (3 ^ k) = (3 ^ (k + 1) - 1) / 2 := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
      have h := geom_sum_mul_add (2 : ℕ) (k + 1)
      change (∑ i ∈ range (k + 1), 3 ^ i) * 2 + 1 = 3 ^ (k + 1) at h
      omega
    rw [sum_eq] at hs
    rcases Nat.lt_or_ge k 3 with small | large
    · interval_cases k
      · exact False.elim ((by decide : ¬ Nat.Prime 4) hs)
      · exact Or.inr (by decide)
    rcases le_or_gt k 12000 with bounded | tail
    · exact (no_triple_through_12000 k large bounded hp ⟨hl, hu, hs⟩).elim
    have low : (3 : ℕ) ^ 40 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at low
    have size : 6046539385975627 < 2 * 3 ^ k - 1 := by omega
    have repSize : 5 < (3 ^ (k + 1) - 1) / 2 := by rw [pow_succ]; omega
    have baseTwo := repunit_character_value_dvd k 2 (by omega) hp hs (by decide) (by omega)
    have baseFive := repunit_character_value_dvd k 5 (by omega) hp hs (by decide) repSize
    have lengthWheel := coprime_small hp (by decide : 0 < 9240) (by omega)
    have pairWheel := wheel k 6046539385975627 9240 (by decide)
      (by decide +kernel) size hl hu
    have no47 := avoid_residue k 47 23 6 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no59 := avoid_residue k 59 29 11 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no127 := avoid_residue k 127 126 54 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no233 := avoid_residue k 233 116 44 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no2089 := avoid_residue k 2089 522 90 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no131 := avoid_residue k 131 65 37 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no137 := avoid_residue k 137 68 58 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no223 := avoid_residue k 223 111 42 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no283 := avoid_residue k 283 141 123 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    have no431 := avoid_residue k 431 43 33 (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) hl hu
    rcases classes_mod_thirty k tail hl hu hp (by omega) with c | c
    · have no251 := avoid_residue k 251 125 40 (by decide) (by decide +kernel)
        (by decide +kernel) (by omega) hl hu
      have no3761 := avoid_residue k 3761 1880 1540 (by decide) (by decide +kernel)
        (by decide +kernel) (by omega) hl hu
      exact (h₁ k tail c hp lengthWheel pairWheel no47 no59 no127 no233 no2089
        no137 no223 no283 no431 no251 no3761 baseTwo baseFive hl hu hs).elim
    · have no601 := avoid_residue k 601 75 42 (by decide) (by decide +kernel)
        (by decide +kernel) (by omega) hl hu
      exact (h₂ k tail c hp lengthWheel pairWheel no47 no59 no127 no233 no2089 no131
        no137 no223 no283 no431 no601 baseTwo baseFive hl hu hs).elim
  · rintro (rfl | rfl)
    · norm_num [sigma_one_apply, Nat.divisors]; decide +kernel
    · norm_num [sigma_one_apply, Nat.divisors]; decide +kernel

end OMA.R_oeis_a249902_R3
