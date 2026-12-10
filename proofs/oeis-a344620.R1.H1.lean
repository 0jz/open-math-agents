import OMAReductions.R_oeis_a344620_R1

namespace A344620H1

private def N : ℕ := 1000001
private def allMask : ℕ := (1 <<< N) - 1

private def geomSum (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => geomSum d q + 2 ^ (q * d)

private theorem geomSum_mul (d q : ℕ) (hd : 1 ≤ d) :
    geomSum d q * (2 ^ d - 1) = 2 ^ (q * d) - 1 := by
  induction q with
  | zero => simp [geomSum]
  | succ q ih =>
    change (geomSum d q + 2 ^ (q * d)) * (2 ^ d - 1) = 2 ^ ((q + 1) * d) - 1
    rw [add_mul, ih]
    have h1 : 1 ≤ 2 ^ (q * d) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
    have hmul : 2 ^ (q * d) * (2 ^ d - 1) = 2 ^ ((q + 1) * d) - 2 ^ (q * d) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show q * d + d = (q + 1) * d by ring]
    rw [hmul]
    have hle : 2 ^ (q * d) ≤ 2 ^ ((q + 1) * d) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    omega

private theorem geomSum_lt (d q : ℕ) (hd : 1 ≤ d) :
    geomSum d q < 2 ^ (q * d) := by
  induction q with
  | zero => simp [geomSum]
  | succ q ih =>
    change geomSum d q + 2 ^ (q * d) < 2 ^ ((q + 1) * d)
    have h1 : 2 ^ (q * d) + 2 ^ (q * d) ≤ 2 ^ ((q + 1) * d) := by
      have h2 : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
      have hmul : 2 ^ (q * d) * 2 ≤ 2 ^ (q * d) * 2 ^ d := Nat.mul_le_mul_left _ h2
      rw [← pow_add, show q * d + d = (q + 1) * d by ring] at hmul
      omega
    omega

private theorem geomSum_split (d q r : ℕ) (hr : r < q) :
    ∃ hi, geomSum d q = geomSum d r + 2 ^ (r * d) * (1 + 2 ^ d * hi) := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases hreq : r = q
    · subst hreq
      refine ⟨0, ?_⟩
      change geomSum d r + 2 ^ (r * d) = geomSum d r + 2 ^ (r * d) * (1 + 2 ^ d * 0)
      ring
    · obtain ⟨hi, hhi⟩ := ih (by omega)
      refine ⟨hi + 2 ^ ((q - r - 1) * d), ?_⟩
      change geomSum d q + 2 ^ (q * d) = _
      rw [hhi]
      have hexp : r * d + (d + (q - r - 1) * d) = q * d := by
        have : r + 1 + (q - r - 1) = q := by omega
        calc r * d + (d + (q - r - 1) * d) = (r + 1 + (q - r - 1)) * d := by ring
          _ = q * d := by rw [this]
      calc geomSum d r + 2 ^ (r * d) * (1 + 2 ^ d * hi) + 2 ^ (q * d)
          = geomSum d r + 2 ^ (r * d) * (1 + 2 ^ d * hi) + 2 ^ (r * d) * (2 ^ d * 2 ^ ((q - r - 1) * d)) := by
            rw [← pow_add, ← pow_add, hexp]
        _ = geomSum d r + 2 ^ (r * d) * (1 + 2 ^ d * (hi + 2 ^ ((q - r - 1) * d))) := by ring

private theorem geomSum_testBit (d q r : ℕ) (hd : 1 ≤ d) (hr : r < q) :
    (geomSum d q).testBit (r * d) = true := by
  obtain ⟨hi, hhi⟩ := geomSum_split d q r hr
  rw [hhi, Nat.testBit_eq_decide_div_mod_eq]
  have hlt : geomSum d r < 2 ^ (r * d) := geomSum_lt d r hd
  have hpos : 0 < 2 ^ (r * d) := pow_pos (by omega) _
  have hdiv : (geomSum d r + 2 ^ (r * d) * (1 + 2 ^ d * hi)) / 2 ^ (r * d) = 1 + 2 ^ d * hi := by
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
  rw [hdiv]
  have heven : 2 ∣ 2 ^ d := by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [pow_succ']
    exact dvd_mul_right 2 _
  rcases heven with ⟨t, ht⟩
  rw [ht]
  have hmod : (1 + 2 * t * hi) % 2 = 1 := by
    rw [show 1 + 2 * t * hi = 1 + 2 * (t * hi) by ring]
    omega
  simp [hmod]

private theorem geomSum_testBit_dvd (d q k : ℕ) (hd : 1 ≤ d)
    (h : (geomSum d q).testBit k = true) : d ∣ k := by
  induction q with
  | zero => simp [geomSum] at h
  | succ q ih =>
    change (geomSum d q + 2 ^ (q * d)).testBit k = true at h
    rcases lt_trichotomy k (q * d) with hlt | heq | hgt
    · rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
      have hpow : 2 ^ (q * d) = 2 ^ k * 2 ^ (q * d - k) := by
        rw [← pow_add, show k + (q * d - k) = q * d by omega]
      have hpos : 0 < 2 ^ k := pow_pos (by omega) _
      rw [hpow, Nat.add_mul_div_left _ _ hpos] at h
      have heven : 2 ∣ 2 ^ (q * d - k) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q * d - k ≠ 0)
        rw [hm, pow_succ']
        exact dvd_mul_right 2 _
      rcases heven with ⟨t, ht⟩
      rw [ht] at h
      have hbit : (geomSum d q).testBit k = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
        omega
      exact ih hbit
    · rw [heq]; exact ⟨q, mul_comm q d⟩
    · have hsum_lt : geomSum d q + 2 ^ (q * d) < 2 ^ k := by
        have hlt0 : geomSum d q < 2 ^ (q * d) := geomSum_lt d q hd
        have hpow_le : 2 ^ (q * d + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ] at hpow_le
        omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hsum_lt] at h
      simp at h

private def mulMask (d : ℕ) : ℕ :=
  let q := (N + d - 1) / d
  (((1 <<< (q * d)) - 1) / ((1 <<< d) - 1)) &&& allMask

private theorem mulMask_eq_geomSum_and (d : ℕ) (hd : 1 ≤ d) :
    mulMask d = geomSum d ((N + d - 1) / d) &&& allMask := by
  unfold mulMask
  dsimp only
  set q := (N + d - 1) / d
  have hshift1 : 1 <<< (q * d) = 2 ^ (q * d) := by rw [Nat.shiftLeft_eq, one_mul]
  have hshift2 : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
  rw [hshift1, hshift2]
  have hden_pos : 0 < 2 ^ d - 1 := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    omega
  rw [← geomSum_mul d q hd, Nat.mul_div_cancel _ hden_pos]

private theorem mulMask_testBit (d k : ℕ) (hd : 1 ≤ d) (hk : k < N) (hdvd : d ∣ k) :
    (mulMask d).testBit k = true := by
  rcases hdvd with ⟨r, rfl⟩
  rw [mulMask_eq_geomSum_and d hd, Nat.testBit_and, Bool.and_eq_true]
  set q := (N + d - 1) / d
  have hrq : r < q := by
    have h1 : r * d < N := by rw [mul_comm]; exact hk
    have h2 : (r + 1) * d ≤ N + d - 1 := by
      have h2a : r * d + d ≤ N + d - 1 := by omega
      calc (r + 1) * d = r * d + d := by ring
        _ ≤ N + d - 1 := h2a
    have h3 : r + 1 ≤ (N + d - 1) / d := (Nat.le_div_iff_mul_le (by omega)).mpr h2
    omega
  refine ⟨?_, ?_⟩
  · rw [mul_comm]; exact geomSum_testBit d q r hd hrq
  · unfold allMask
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hk

private theorem mulMask_dvd (d k : ℕ) (hd : 1 ≤ d) (h : (mulMask d).testBit k = true) :
    d ∣ k := by
  rw [mulMask_eq_geomSum_and d hd, Nat.testBit_and, Bool.and_eq_true] at h
  exact geomSum_testBit_dvd d ((N + d - 1) / d) k hd h.1

private theorem resMask_mod (d r k : ℕ) (hd : 1 ≤ d) (hr : r < d)
    (h : ((mulMask d) <<< r).testBit k = true) : k % d = r := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  have hdvd : d ∣ k - r := mulMask_dvd d (k - r) hd h.2
  rcases hdvd with ⟨m, hm⟩
  have hk : k = r + d * m := by omega
  rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private theorem resMask_of_mod (d r k : ℕ) (hd : 1 ≤ d) (hr : r < d) (hk : k < N)
    (hmod : k % d = r) : ((mulMask d) <<< r).testBit k = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  have hle : r ≤ k := by rw [← hmod]; exact Nat.mod_le k d
  refine ⟨hle, mulMask_testBit d (k - r) hd (by omega) ⟨k / d, by have := Nat.div_add_mod k d; omega⟩⟩

private def properMulMask (d : ℕ) : ℕ :=
  ((mulMask d) <<< (2 * d)) &&& allMask

private theorem properMulMask_not_prime (d p : ℕ) (hd : 2 ≤ d) (hp : p.Prime) :
    (properMulMask d).testBit p = false := by
  cases hb : (properMulMask d).testBit p
  · rfl
  · exfalso
    unfold properMulMask at hb
    rw [Nat.testBit_and, Bool.and_eq_true] at hb
    have hs := hb.1
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hs
    have hdvd : d ∣ p - 2 * d := mulMask_dvd d (p - 2 * d) (by omega) hs.2
    rcases hdvd with ⟨m, hm⟩
    have hdp : d ∣ p := ⟨m + 2, by rw [mul_add]; omega⟩
    rcases hp.eq_one_or_self_of_dvd d hdp with h1 | h2
    · omega
    · omega

private def isPrime1000 (p : ℕ) : Bool :=
  if p < 2 then false
  else if p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13 ||
          p == 17 || p == 19 || p == 23 || p == 29 || p == 31 then true
  else decide (p % 2 != 0) && decide (p % 3 != 0) && decide (p % 5 != 0) &&
       decide (p % 7 != 0) && decide (p % 11 != 0) && decide (p % 13 != 0) &&
       decide (p % 17 != 0) && decide (p % 19 != 0) && decide (p % 23 != 0) &&
       decide (p % 29 != 0) && decide (p % 31 != 0)

private def compTree : ℕ → ℕ → ℕ
  | 0, d => if 2 ≤ d && d ≤ 1000 && isPrime1000 d then properMulMask d else 0
  | k + 1, d => compTree k d ||| compTree k (d + 2 ^ k)

private theorem compTree_false_of_prime (k i p : ℕ) (hp : p.Prime) :
    (compTree k i).testBit p = false := by
  induction k generalizing i with
  | zero =>
    unfold compTree
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact properMulMask_not_prime i p hc.1.1 hp
    · simp
  | succ k ih =>
    unfold compTree
    rw [Nat.testBit_or, ih i, ih (i + 2 ^ k)]
    rfl

private def compMask : ℕ := compTree 10 0 ||| 3
private def primeMask : ℕ := allMask ^^^ compMask
private def hiMask : ℕ := allMask ^^^ ((1 <<< 829) - 1)

private theorem primeMask_of_prime (p : ℕ) (hp : p.Prime) (hpN : p < N) :
    primeMask.testBit p = true := by
  unfold primeMask
  rw [Nat.testBit_xor]
  have hall : allMask.testBit p = true := by
    unfold allMask
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hpN
  have hcomp : compMask.testBit p = false := by
    unfold compMask
    rw [Nat.testBit_or, compTree_false_of_prime 10 0 p hp]
    have h3 : (3 : ℕ).testBit p = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hp2 : 2 ≤ p := hp.two_le
      have hgt : 3 < 2 ^ p := by
        calc 3 < 2 ^ 2 := by norm_num
          _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp2
      rw [Nat.div_eq_of_lt hgt]
      simp
    rw [h3]; rfl
  rw [hall, hcomp]; rfl

-- Binary modular power (depth 6, covers q/2 < 64 for all q <= 97)
private def powModB (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    let r := powModB m a k (e / 2)
    let r2 := (r * r) % m
    if e % 2 == 1 then (r2 * a) % m else r2

private theorem powModB_eq (m a k e : ℕ) (he : e < 2 ^ k) : powModB m a k e = a ^ e % m := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by omega
    subst this; simp [powModB]
  | succ k ih =>
    unfold powModB
    dsimp only
    have hlt : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    rw [ih (e / 2) hlt]
    split_ifs with hodd
    · rw [beq_iff_eq] at hodd
      have heq : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [heq, pow_succ, two_mul, pow_add]
      simp only [Nat.mul_mod, Nat.mod_mod]
    · have heven : e % 2 = 0 := by rw [beq_iff_eq] at hodd; omega
      have heq : e = 2 * (e / 2) := by omega
      conv_rhs => rw [heq, two_mul, pow_add]
      simp only [Nat.mul_mod, Nat.mod_mod]

private theorem jacobiSym_mod_of_powModB (q r : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) (hq128 : q < 128)
    (hr0 : 0 < r) (hrlt : r < q) :
    (powModB q r 6 (q / 2) = 1 → jacobiSym (r : ℤ) q = 1) ∧
    (jacobiSym (r : ℤ) q = 1 → powModB q r 6 (q / 2) = 1) := by
  have hpeq : powModB q r 6 (q / 2) = r ^ (q / 2) % q := powModB_eq q r 6 (q / 2) (by omega)
  haveI : Fact q.Prime := ⟨hq⟩
  have heuler := legendreSym.eq_pow q (r : ℤ)
  rw [jacobiSym.legendreSym.to_jacobiSym] at heuler
  have hndvd : ¬ q ∣ r := Nat.not_dvd_of_pos_of_lt hr0 hrlt
  have hrz : ((r : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have : (r : ZMod q) = 0 := by simpa using h0
    exact hndvd ((ZMod.natCast_eq_zero_iff r q).mp this)
  have hval_or : jacobiSym (r : ℤ) q = 1 ∨ jacobiSym (r : ℤ) q = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact legendreSym.eq_one_or_neg_one q hrz
  have hpow_zmod : ((powModB q r 6 (q / 2) : ℕ) : ZMod q) = ((r : ℤ) : ZMod q) ^ (q / 2) := by
    rw [hpeq, ZMod.natCast_mod]
    push_cast; rfl
  constructor
  · intro hp1
    rw [hp1] at hpow_zmod
    have heq : ((jacobiSym (r : ℤ) q : ℤ) : ZMod q) = (1 : ZMod q) := by
      rw [heuler, ← hpow_zmod]; simp
    rcases hval_or with h1 | hm1
    · exact h1
    · rw [hm1] at heq
      have h2zero : ((2 : ℕ) : ZMod q) = 0 := by
        have h11 : (1 : ZMod q) + 1 = 0 := by
          have : (-1 : ZMod q) = 1 := by simpa using heq
          linear_combination -this
        calc ((2 : ℕ) : ZMod q) = (1 : ZMod q) + 1 := by norm_num
          _ = 0 := h11
      have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2zero
      have := Nat.le_of_dvd (by omega) h2dvd
      omega
  · intro hj1
    rw [hj1] at heuler
    have h1 : ((powModB q r 6 (q / 2) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      rw [hpow_zmod, ← heuler]; simp
    have hmod_eq : powModB q r 6 (q / 2) % q = 1 % q := by
      rw [ZMod.natCast_eq_natCast_iff'] at h1
      exact h1
    have hpm_lt : powModB q r 6 (q / 2) < q := by
      rw [hpeq]; exact Nat.mod_lt _ (by omega)
    rw [Nat.mod_eq_of_lt hpm_lt, Nat.mod_eq_of_lt (by omega)] at hmod_eq
    exact hmod_eq

private def qrModTree (q : ℕ) : ℕ → ℕ → ℕ
  | 0, r =>
    if 0 < r && r < q && powModB q r 6 (q / 2) == 1 then
      ((mulMask q) <<< r) &&& allMask
    else 0
  | d + 1, r => qrModTree q d r ||| qrModTree q d (r + 2 ^ d)

private theorem qrModTree_sound (q d i p : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) (hq128 : q < 128)
    (h : (qrModTree q d i).testBit p = true) :
    p % q ≠ 0 ∧ jacobiSym (p : ℤ) q = 1 := by
  induction d generalizing i with
  | zero =>
    unfold qrModTree at h
    split_ifs at h with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      have hmod : p % q = i := resMask_mod q i p (by omega) hc.1.2 h.1
      have hj := (jacobiSym_mod_of_powModB q i hq hq3 hq128 hc.1.1 hc.1.2).1 hc.2
      refine ⟨by omega, ?_⟩
      rw [jacobiSym.mod_left]
      have hcast : ((p : ℤ) % (q : ℕ)) = (i : ℤ) := by exact_mod_cast hmod
      rw [hcast]; exact hj
    · simp at h
  | succ d ih =>
    unfold qrModTree at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ih i h1
    · exact ih (i + 2 ^ d) h2

private theorem qrModTree_complete (q d i p : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q)
    (hpN : p < N) (hi : i ≤ p % q) (hlt : p % q < i + 2 ^ d)
    (hr0 : 0 < p % q) (hpm : powModB q (p % q) 6 (q / 2) = 1) :
    (qrModTree q d i).testBit p = true := by
  induction d generalizing i with
  | zero =>
    have heq : p % q = i := by omega
    unfold qrModTree
    have hrlt : i < q := by rw [← heq]; exact Nat.mod_lt p (by omega)
    have hrlt' : p % q < q := Nat.mod_lt p (by omega)
    have hc : (decide (0 < i) && decide (i < q) && (powModB q i 6 (q / 2) == 1)) = true := by
      simp [← heq, hr0, hrlt', hpm]
    simp only [hc, ↓reduceIte]
    rw [Nat.testBit_and, Bool.and_eq_true]
    refine ⟨resMask_of_mod q i p (by omega) hrlt hpN heq, ?_⟩
    unfold allMask
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hpN
  | succ d ih =>
    unfold qrModTree
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases hmid : p % q < i + 2 ^ d
    · exact Or.inl (ih i hi hmid)
    · exact Or.inr (ih (i + 2 ^ d) (by omega) (by rw [Nat.pow_succ] at hlt; omega))

private def mod4_1 : ℕ := ((mulMask 4) <<< 1) &&& allMask
private def mod4_3 : ℕ := ((mulMask 4) <<< 3) &&& allMask

private def oddPrimePN (q : ℕ) : ℕ × ℕ :=
  let qr := qrModTree q 7 0
  let cop := allMask ^^^ mulMask q
  let nqr := cop ^^^ qr
  if q % 4 == 1 then (qr, nqr)
  else ((mod4_1 &&& qr) ||| (mod4_3 &&& nqr), (mod4_1 &&& nqr) ||| (mod4_3 &&& qr))

private theorem oddPrimePN_sound (q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) (hq128 : q < 128) (p : ℕ)
    (hpN : p < N) (hodd : Odd p) :
    ((oddPrimePN q).1.testBit p = true → jacobiSym (q : ℤ) p = 1) ∧
    ((oddPrimePN q).2.testBit p = true → jacobiSym (q : ℤ) p = -1) := by
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hqr_rec : jacobiSym (q : ℤ) p = (-1) ^ (q / 2 * (p / 2)) * jacobiSym (p : ℤ) q :=
    jacobiSym.quadratic_reciprocity hqodd hodd
  have hnqr_sound : ∀ h : ((allMask ^^^ mulMask q) ^^^ qrModTree q 7 0).testBit p = true,
      jacobiSym (p : ℤ) q = -1 := by
    intro h
    rw [Nat.testBit_xor, Nat.testBit_xor] at h
    have hall : allMask.testBit p = true := by
      unfold allMask
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hpN
    rw [hall] at h
    have hndvd : (mulMask q).testBit p = false := by
      cases hm : (mulMask q).testBit p
      · rfl
      · exfalso
        have hd : q ∣ p := mulMask_dvd q p (by omega) hm
        have hqr0 : (qrModTree q 7 0).testBit p = false := by
          cases hb : (qrModTree q 7 0).testBit p
          · rfl
          · exfalso
            have := (qrModTree_sound q 7 0 p hq hq3 hq128 hb).1
            exact this (Nat.mod_eq_zero_of_dvd hd)
        rw [hm, hqr0] at h; simp at h
    have hnotqr : (qrModTree q 7 0).testBit p = false := by
      rw [hndvd] at h
      cases hb : (qrModTree q 7 0).testBit p
      · rfl
      · rw [hb] at h; simp at h
    have hmod_ne : p % q ≠ 0 := by
      intro h0
      have := mulMask_testBit q p (by omega) hpN (Nat.dvd_of_mod_eq_zero h0)
      rw [this] at hndvd; exact Bool.noConfusion hndvd
    haveI : Fact q.Prime := ⟨hq⟩
    have hpz : ((p : ℤ) : ZMod q) ≠ 0 := by
      intro h0
      have : (p : ZMod q) = 0 := by simpa using h0
      exact hmod_ne (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff p q).mp this))
    have hor : jacobiSym (p : ℤ) q = 1 ∨ jacobiSym (p : ℤ) q = -1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      exact legendreSym.eq_one_or_neg_one q hpz
    rcases hor with h1 | hm1
    · exfalso
      have hjr : jacobiSym ((p % q : ℕ) : ℤ) q = 1 := by
        rw [Int.natCast_emod, ← jacobiSym.mod_left, h1]
      have hrlt : p % q < q := Nat.mod_lt p (by omega)
      have hpm := (jacobiSym_mod_of_powModB q (p % q) hq hq3 hq128 (by omega) hrlt).2 hjr
      have hbit := qrModTree_complete q 7 0 p hq hq3 hpN (Nat.zero_le _) (by omega) (by omega) hpm
      rw [hbit] at hnotqr; exact Bool.noConfusion hnotqr
    · exact hm1
  have hmod4_1_sound : mod4_1.testBit p = true → p % 4 = 1 := by
    intro h; unfold mod4_1 at h; rw [Nat.testBit_and, Bool.and_eq_true] at h
    exact resMask_mod 4 1 p (by omega) (by omega) h.1
  have hmod4_3_sound : mod4_3.testBit p = true → p % 4 = 3 := by
    intro h; unfold mod4_3 at h; rw [Nat.testBit_and, Bool.and_eq_true] at h
    exact resMask_mod 4 3 p (by omega) (by omega) h.1
  unfold oddPrimePN
  dsimp only
  split_ifs with hq1
  · rw [beq_iff_eq] at hq1
    have hsign : (-1 : ℤ) ^ (q / 2 * (p / 2)) = 1 := by
      have hev : Even (q / 2 * (p / 2)) := by
        refine ⟨(q / 4) * (p / 2), ?_⟩
        have hq2 : q / 2 = q / 4 + q / 4 := by omega
        rw [hq2, add_mul]
      exact hev.neg_one_pow
    constructor
    · intro h
      have h1 := (qrModTree_sound q 7 0 p hq hq3 hq128 h).2
      rw [hqr_rec, hsign, one_mul, h1]
    · intro h
      have hm1 := hnqr_sound h
      rw [hqr_rec, hsign, one_mul, hm1]
  · have hq3mod : q % 4 = 3 := by
      rw [beq_iff_eq] at hq1
      rcases hqodd with ⟨k, hk⟩
      omega
    have hsign1 : p % 4 = 1 → (-1 : ℤ) ^ (q / 2 * (p / 2)) = 1 := by
      intro hp1
      have hev : Even (q / 2 * (p / 2)) := by
        refine ⟨(q / 2) * (p / 4), ?_⟩
        have hp2 : p / 2 = p / 4 + p / 4 := by omega
        rw [hp2, mul_add]
      exact hev.neg_one_pow
    have hsign3 : p % 4 = 3 → (-1 : ℤ) ^ (q / 2 * (p / 2)) = -1 := by
      intro hp3
      have hodd' : Odd (q / 2 * (p / 2)) := by
        have h1 : Odd (q / 2) := ⟨q / 4, by omega⟩
        have h2 : Odd (p / 2) := ⟨p / 4, by omega⟩
        exact h1.mul h2
      exact hodd'.neg_one_pow
    constructor
    · intro h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · rw [Nat.testBit_and, Bool.and_eq_true] at h1
        rw [hqr_rec, hsign1 (hmod4_1_sound h1.1), (qrModTree_sound q 7 0 p hq hq3 hq128 h1.2).2]; rfl
      · rw [Nat.testBit_and, Bool.and_eq_true] at h2
        rw [hqr_rec, hsign3 (hmod4_3_sound h2.1), hnqr_sound h2.2]; rfl
    · intro h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · rw [Nat.testBit_and, Bool.and_eq_true] at h1
        rw [hqr_rec, hsign1 (hmod4_1_sound h1.1), hnqr_sound h1.2]; rfl
      · rw [Nat.testBit_and, Bool.and_eq_true] at h2
        rw [hqr_rec, hsign3 (hmod4_3_sound h2.1), (qrModTree_sound q 7 0 p hq hq3 hq128 h2.2).2]; rfl

private def qPN_2 : ℕ × ℕ := ((((mulMask 8) <<< 1) ||| ((mulMask 8) <<< 7)) &&& allMask, (((mulMask 8) <<< 3) ||| ((mulMask 8) <<< 5)) &&& allMask)
private def qPN_3 : ℕ × ℕ := oddPrimePN 3
private def qPN_5 : ℕ × ℕ := oddPrimePN 5
private def qPN_7 : ℕ × ℕ := oddPrimePN 7
private def qPN_11 : ℕ × ℕ := oddPrimePN 11
private def qPN_13 : ℕ × ℕ := oddPrimePN 13
private def qPN_17 : ℕ × ℕ := oddPrimePN 17
private def qPN_19 : ℕ × ℕ := oddPrimePN 19
private def qPN_23 : ℕ × ℕ := oddPrimePN 23
private def qPN_29 : ℕ × ℕ := oddPrimePN 29
private def qPN_31 : ℕ × ℕ := oddPrimePN 31
private def qPN_37 : ℕ × ℕ := oddPrimePN 37
private def qPN_41 : ℕ × ℕ := oddPrimePN 41
private def qPN_43 : ℕ × ℕ := oddPrimePN 43
private def qPN_47 : ℕ × ℕ := oddPrimePN 47
private def qPN_53 : ℕ × ℕ := oddPrimePN 53
private def qPN_59 : ℕ × ℕ := oddPrimePN 59
private def qPN_61 : ℕ × ℕ := oddPrimePN 61
private def qPN_67 : ℕ × ℕ := oddPrimePN 67
private def qPN_71 : ℕ × ℕ := oddPrimePN 71
private def qPN_73 : ℕ × ℕ := oddPrimePN 73
private def qPN_83 : ℕ × ℕ := oddPrimePN 83
private def qPN_89 : ℕ × ℕ := oddPrimePN 89
private def qPN_97 : ℕ × ℕ := oddPrimePN 97

private theorem qPN_2_sound (p : ℕ) (_hpN : p < N) (hodd : Odd p) :
    (qPN_2.1.testBit p = true → jacobiSym (2 : ℤ) p = 1) ∧
    (qPN_2.2.testBit p = true → jacobiSym (2 : ℤ) p = -1) := by
  have hat2 := jacobiSym.at_two hodd
  rw [ZMod.χ₈_nat_eq_if_mod_eight] at hat2
  have hpmod2 : p % 2 ≠ 0 := by rcases hodd with ⟨k, rfl⟩; omega
  constructor
  · intro h
    unfold qPN_2 at h
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at h
    have hmod : p % 8 = 1 ∨ p % 8 = 7 := by
      rcases h.1 with h1 | h7
      · left; exact resMask_mod 8 1 p (by omega) (by omega) h1
      · right; exact resMask_mod 8 7 p (by omega) (by omega) h7
    rw [hat2]; simp [hpmod2, hmod]
  · intro h
    unfold qPN_2 at h
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at h
    have hmod : p % 8 = 3 ∨ p % 8 = 5 := by
      rcases h.1 with h3 | h5
      · left; exact resMask_mod 8 3 p (by omega) (by omega) h3
      · right; exact resMask_mod 8 5 p (by omega) (by omega) h5
    have hnot : ¬ (p % 8 = 1 ∨ p % 8 = 7) := by omega
    rw [hat2]; simp [hpmod2, hnot]

private def lookupQPN : ℕ → ℕ × ℕ
  | 2 => qPN_2
  | 3 => qPN_3
  | 5 => qPN_5
  | 7 => qPN_7
  | 11 => qPN_11
  | 13 => qPN_13
  | 17 => qPN_17
  | 19 => qPN_19
  | 23 => qPN_23
  | 29 => qPN_29
  | 31 => qPN_31
  | 37 => qPN_37
  | 41 => qPN_41
  | 43 => qPN_43
  | 47 => qPN_47
  | 53 => qPN_53
  | 59 => qPN_59
  | 61 => qPN_61
  | 67 => qPN_67
  | 71 => qPN_71
  | 73 => qPN_73
  | 83 => qPN_83
  | 89 => qPN_89
  | 97 => qPN_97
  | _ => (0, 0)

private theorem lookupQPN_sound (q p : ℕ) (hp : p < N) (hodd : Odd p) :
    ((lookupQPN q).1.testBit p = true → jacobiSym (q : ℤ) p = 1) ∧
    ((lookupQPN q).2.testBit p = true → jacobiSym (q : ℤ) p = -1) := by
  unfold lookupQPN
  split
  · exact qPN_2_sound p hp hodd
  · exact oddPrimePN_sound 3 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 5 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 7 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 11 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 13 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 17 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 19 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 23 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 29 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 31 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 37 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 41 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 43 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 47 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 53 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 59 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 61 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 67 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 71 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 73 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 83 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 89 (by norm_num) (by decide) (by decide) p hp hodd
  · exact oddPrimePN_sound 97 (by norm_num) (by decide) (by decide) p hp hodd
  · constructor <;> (intro h; simp at h)
private def prodPN : List ℕ → ℕ × ℕ
  | [] => (allMask, 0)
  | q :: rest =>
    let (p1, n1) := lookupQPN q
    let (p2, n2) := prodPN rest
    ((p1 &&& p2) ||| (n1 &&& n2), (p1 &&& n2) ||| (n1 &&& p2))

private theorem prodPN_sound (qs : List ℕ) (p : ℕ) (hp : p < N) (hodd : Odd p) :
    ((prodPN qs).1.testBit p = true → jacobiSym ((qs.prod : ℕ) : ℤ) p = 1) ∧
    ((prodPN qs).2.testBit p = true → jacobiSym ((qs.prod : ℕ) : ℤ) p = -1) := by
  induction qs with
  | nil =>
    constructor
    · intro _; simp
    · intro h; simp [prodPN] at h
  | cons q rest ih =>
    have hq := lookupQPN_sound q p hp hodd
    simp only [List.prod_cons, Nat.cast_mul, jacobiSym.mul_left]
    unfold prodPN
    dsimp only
    constructor
    · intro h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · rw [Nat.testBit_and, Bool.and_eq_true] at h1
        rw [hq.1 h1.1, ih.1 h1.2]; rfl
      · rw [Nat.testBit_and, Bool.and_eq_true] at h2
        rw [hq.2 h2.1, ih.2 h2.2]; rfl
    · intro h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · rw [Nat.testBit_and, Bool.and_eq_true] at h1
        rw [hq.1 h1.1, ih.2 h1.2]; rfl
      · rw [Nat.testBit_and, Bool.and_eq_true] at h2
        rw [hq.2 h2.1, ih.1 h2.2]; rfl

private theorem jacobiSym_sq_mul (p s m : ℕ) (hp : p.Prime) (hs0 : 0 < s) (hslt : s < p) :
    jacobiSym ((s * s * m : ℕ) : ℤ) p = jacobiSym (m : ℤ) p := by
  have hcop : Nat.Coprime s p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hs0 hslt)).symm
  have hgcd : (s : ℤ).gcd p = 1 := by exact_mod_cast hcop
  have hsq : jacobiSym ((s : ℤ) ^ 2) p = 1 := jacobiSym.sq_one' hgcd
  have hcast : ((s * s * m : ℕ) : ℤ) = (s : ℤ) ^ 2 * (m : ℤ) := by push_cast; ring
  rw [hcast, jacobiSym.mul_left, hsq, one_mul]

private theorem jacobiSym_of_sq_mod (p c x : ℕ) (hp : p.Prime) (hc0 : 0 < c) (hclt : c < p)
    (hx : (x * x) % p = c % p) : jacobiSym (c : ℤ) p = 1 := by
  have hndvd : ¬ p ∣ x := by
    intro hdvd
    have h0 : (x * x) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdvd x)
    rw [h0] at hx
    exact Nat.not_dvd_of_pos_of_lt hc0 hclt (Nat.dvd_of_mod_eq_zero hx.symm)
  have hcop : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hgcd : (x : ℤ).gcd p = 1 := by exact_mod_cast hcop
  have hmod_z : ((c : ℤ) % (p : ℕ)) = (((x : ℤ) ^ 2) % (p : ℕ)) := by
    have : (c % p : ℕ) = ((x * x) % p : ℕ) := hx.symm
    have h2 : ((c : ℕ) : ℤ) % (p : ℕ) = (((x * x : ℕ) : ℤ) % (p : ℕ)) := by exact_mod_cast this
    simpa [sq] using h2
  rw [jacobiSym.mod_left, hmod_z, ← jacobiSym.mod_left]
  exact jacobiSym.sq_one' hgcd

private inductive ATree
  | empty
  | leaf (a s1 : ℕ) (q1 : List ℕ) (s2 : ℕ) (q2 : List ℕ) (s3 : ℕ) (q3 : List ℕ)
  | node (l r : ATree)

private def aTreeValid : ATree → Bool
  | .empty => true
  | .leaf a s1 q1 s2 q2 s3 q3 =>
    decide (2 ≤ a) && decide (0 < s1) && decide (0 < s2) && decide (0 < s3) &&
    decide (2 * a == s1 * s1 * q1.prod) &&
    decide (a * a - 1 == s2 * s2 * q2.prod) &&
    decide (a * a + 1 == s3 * s3 * q3.prod)
  | .node l r => aTreeValid l && aTreeValid r

private def aTreeMask : ATree → ℕ
  | .empty => 0
  | .leaf a _ q1 _ q2 _ q3 =>
    (prodPN q1).1 &&& (prodPN q2).1 &&& (prodPN q3).1 &&& (allMask ^^^ ((1 <<< (a * a + 2)) - 1))
  | .node l r => aTreeMask l ||| aTreeMask r

private theorem aTreeMask_sound (t : ATree) (hv : aTreeValid t = true) (p : ℕ)
    (hp : p.Prime) (hpN : p < N) (hodd : Odd p) (h : (aTreeMask t).testBit p = true) :
    ∃ a ∈ Finset.Icc 2 (p - 2).sqrt,
      jacobiSym (2 * a : ℕ) p + jacobiSym (a ^ 2 - 1 : ℕ) p + jacobiSym (a ^ 2 + 1 : ℕ) p = 3 := by
  induction t with
  | empty => simp [aTreeMask] at h
  | leaf a s1 q1 s2 q2 s3 q3 =>
    unfold aTreeValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    obtain ⟨⟨⟨⟨⟨⟨ha2, hs1⟩, hs2⟩, hs3⟩, heq1⟩, heq2⟩, heq3⟩ := hv
    unfold aTreeMask at h
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, hlo⟩ := h
    rw [Nat.testBit_xor] at hlo
    have hall : allMask.testBit p = true := by
      unfold allMask
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hpN
    rw [hall] at hlo
    have hnotlt : ((1 <<< (a * a + 2)) - 1).testBit p = false := by
      cases hb : ((1 <<< (a * a + 2)) - 1).testBit p
      · rfl
      · rw [hb] at hlo; simp at hlo
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_false_iff_not] at hnotlt
    have hple : a * a + 2 ≤ p := by omega
    have hj1 : jacobiSym ((q1.prod : ℕ) : ℤ) p = 1 := (prodPN_sound q1 p hpN hodd).1 h1
    have hj2 : jacobiSym ((q2.prod : ℕ) : ℤ) p = 1 := (prodPN_sound q2 p hpN hodd).1 h2
    have hj3 : jacobiSym ((q3.prod : ℕ) : ℤ) p = 1 := (prodPN_sound q3 p hpN hodd).1 h3
    have hq1_pos : 0 < q1.prod := by
      by_contra h0; push_neg at h0; have : q1.prod = 0 := by omega
      rw [this] at heq1; omega
    have hq2_pos : 0 < q2.prod := by
      by_contra h0; push_neg at h0; have : q2.prod = 0 := by omega
      have haa : 4 ≤ a * a := by nlinarith
      rw [this] at heq2; omega
    have hq3_pos : 0 < q3.prod := by
      by_contra h0; push_neg at h0; have : q3.prod = 0 := by omega
      rw [this] at heq3; omega
    have hs1_lt : s1 < p := by nlinarith
    have hs2_lt : s2 < p := by
      have hsq2 : s2 * s2 ≤ s2 * s2 * q2.prod := Nat.le_mul_of_pos_right _ hq2_pos
      have hle2 : s2 * s2 ≤ a * a := by omega
      nlinarith
    have hs3_lt : s3 < p := by
      have hsq3 : s3 * s3 ≤ s3 * s3 * q3.prod := Nat.le_mul_of_pos_right _ hq3_pos
      have hle3 : s3 * s3 ≤ a * a + 1 := by omega
      nlinarith
    have hjac1 : jacobiSym ((2 * a : ℕ) : ℤ) p = 1 := by
      rw [heq1, jacobiSym_sq_mul p s1 q1.prod hp hs1 hs1_lt, hj1]
    have hjac2 : jacobiSym ((a ^ 2 - 1 : ℕ) : ℤ) p = 1 := by
      rw [show a ^ 2 - 1 = a * a - 1 by ring_nf, heq2, jacobiSym_sq_mul p s2 q2.prod hp hs2 hs2_lt, hj2]
    have hjac3 : jacobiSym ((a ^ 2 + 1 : ℕ) : ℤ) p = 1 := by
      rw [show a ^ 2 + 1 = a * a + 1 by ring_nf, heq3, jacobiSym_sq_mul p s3 q3.prod hp hs3 hs3_lt, hj3]
    refine ⟨a, Finset.mem_Icc.mpr ⟨ha2, Nat.le_sqrt.mpr (by omega)⟩, ?_⟩
    rw [hjac1, hjac2, hjac3]; norm_num
  | node l r ihl ihr =>
    unfold aTreeValid at hv; rw [Bool.and_eq_true] at hv
    unfold aTreeMask at h; rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hl | hr
    · exact ihl hv.1 hl
    · exact ihr hv.2 hr

private inductive RTree
  | empty
  | leaf (p a x1 x2 x3 : ℕ)
  | node (l r : RTree)

private def rTreeValid : RTree → Bool
  | .empty => true
  | .leaf p a x1 x2 x3 =>
    decide (2 ≤ a) && decide (a * a + 2 ≤ p) &&
    decide ((x1 * x1) % p == (2 * a) % p) &&
    decide ((x2 * x2) % p == (a * a - 1) % p) &&
    decide ((x3 * x3) % p == (a * a + 1) % p)
  | .node l r => rTreeValid l && rTreeValid r

private def rTreeMask : RTree → ℕ
  | .empty => 0
  | .leaf p _ _ _ _ => 1 <<< p
  | .node l r => rTreeMask l ||| rTreeMask r

private theorem rTreeMask_sound (t : RTree) (hv : rTreeValid t = true) (p : ℕ) (hp : p.Prime)
    (h : (rTreeMask t).testBit p = true) :
    ∃ a ∈ Finset.Icc 2 (p - 2).sqrt,
      jacobiSym (2 * a : ℕ) p + jacobiSym (a ^ 2 - 1 : ℕ) p + jacobiSym (a ^ 2 + 1 : ℕ) p = 3 := by
  induction t with
  | empty => simp [rTreeMask] at h
  | leaf p0 a x1 x2 x3 =>
    unfold rTreeMask at h
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h
    subst p0
    unfold rTreeValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    obtain ⟨⟨⟨⟨ha2, hple⟩, hx1⟩, hx2⟩, hx3⟩ := hv
    have hjac1 : jacobiSym ((2 * a : ℕ) : ℤ) p = 1 :=
      jacobiSym_of_sq_mod p (2 * a) x1 hp (by omega) (by nlinarith) hx1
    have hjac2 : jacobiSym ((a ^ 2 - 1 : ℕ) : ℤ) p = 1 := by
      rw [show a ^ 2 - 1 = a * a - 1 by ring_nf]
      have haa : 4 ≤ a * a := by nlinarith
      exact jacobiSym_of_sq_mod p (a * a - 1) x2 hp (by omega) (by omega) hx2
    have hjac3 : jacobiSym ((a ^ 2 + 1 : ℕ) : ℤ) p = 1 := by
      rw [show a ^ 2 + 1 = a * a + 1 by ring_nf]
      exact jacobiSym_of_sq_mod p (a * a + 1) x3 hp (by omega) (by omega) hx3
    refine ⟨a, Finset.mem_Icc.mpr ⟨ha2, Nat.le_sqrt.mpr (by omega)⟩, ?_⟩
    rw [hjac1, hjac2, hjac3]; norm_num
  | node l r ihl ihr =>
    unfold rTreeValid at hv; rw [Bool.and_eq_true] at hv
    unfold rTreeMask at h; rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hl | hr
    · exact ihl hv.1 hl
    · exact ihr hv.2 hr

private def aTree : ATree :=
  (ATree.node (ATree.node (ATree.node (ATree.node (ATree.node (ATree.leaf 2 2 [] 1 [3] 1 [5]) (ATree.leaf 4 2 [2] 1 [3, 5] 1 [17])) (ATree.node (ATree.leaf 5 1 [2, 5] 2 [2, 3] 1 [2, 13]) (ATree.node (ATree.leaf 6 2 [3] 1 [5, 7] 1 [37]) (ATree.leaf 7 1 [2, 7] 4 [3] 5 [2])))) (ATree.node (ATree.node (ATree.leaf 8 4 [] 3 [7] 1 [5, 13]) (ATree.leaf 9 3 [2] 4 [5] 1 [2, 41])) (ATree.node (ATree.leaf 11 1 [2, 11] 2 [2, 3, 5] 1 [2, 61]) (ATree.node (ATree.leaf 12 2 [2, 3] 1 [11, 13] 1 [5, 29]) (ATree.leaf 13 1 [2, 13] 2 [2, 3, 7] 1 [2, 5, 17]))))) (ATree.node (ATree.node (ATree.node (ATree.leaf 17 1 [2, 17] 12 [2] 1 [2, 5, 29]) (ATree.leaf 18 6 [] 1 [17, 19] 5 [13])) (ATree.node (ATree.leaf 21 1 [2, 3, 7] 2 [2, 5, 11] 1 [2, 13, 17]) (ATree.node (ATree.leaf 22 2 [11] 1 [3, 7, 23] 1 [5, 97]) (ATree.leaf 23 1 [2, 23] 4 [3, 11] 1 [2, 5, 53])))) (ATree.node (ATree.node (ATree.leaf 27 3 [2, 3] 2 [2, 7, 13] 1 [2, 5, 73]) (ATree.node (ATree.leaf 30 2 [3, 5] 1 [29, 31] 1 [17, 53]) (ATree.leaf 31 1 [2, 31] 8 [3, 5] 1 [2, 13, 37]))) (ATree.node (ATree.leaf 32 8 [] 1 [3, 11, 31] 5 [41]) (ATree.node (ATree.leaf 34 2 [17] 1 [3, 5, 7, 11] 1 [13, 89]) (ATree.leaf 38 2 [19] 1 [3, 13, 37] 17 [5])))))) (ATree.node (ATree.node (ATree.node (ATree.node (ATree.leaf 41 1 [2, 41] 4 [3, 5, 7] 29 [2]) (ATree.leaf 43 1 [2, 43] 2 [2, 3, 7, 11] 5 [2, 37])) (ATree.node (ATree.leaf 46 2 [23] 3 [5, 47] 1 [29, 73]) (ATree.node (ATree.leaf 47 1 [2, 47] 4 [2, 3, 23] 1 [2, 5, 13, 17]) (ATree.leaf 50 10 [] 7 [3, 17] 1 [41, 61])))) (ATree.node (ATree.node (ATree.leaf 55 1 [2, 5, 11] 12 [3, 7] 1 [2, 17, 89]) (ATree.leaf 57 1 [2, 3, 19] 4 [7, 29] 5 [2, 5, 13])) (ATree.node (ATree.leaf 68 2 [2, 17] 1 [3, 23, 67] 5 [5, 37]) (ATree.node (ATree.leaf 70 2 [5, 7] 1 [3, 23, 71] 13 [29]) (ATree.leaf 72 12 [] 1 [71, 73] 1 [5, 17, 61]))))) (ATree.node (ATree.node (ATree.node (ATree.leaf 73 1 [2, 73] 12 [37] 1 [2, 5, 13, 41]) (ATree.leaf 75 5 [2, 3] 2 [2, 19, 37] 1 [2, 29, 97])) (ATree.node (ATree.leaf 83 1 [2, 83] 2 [2, 3, 7, 41] 1 [2, 5, 13, 53]) (ATree.node (ATree.leaf 99 3 [2, 11] 70 [2] 13 [2, 29]) (ATree.leaf 117 3 [2, 13] 2 [2, 29, 59] 37 [2, 5])))) (ATree.node (ATree.node (ATree.leaf 119 1 [2, 7, 17] 4 [3, 5, 59] 1 [2, 73, 97]) (ATree.node (ATree.leaf 123 1 [2, 3, 41] 2 [2, 31, 61] 1 [2, 5, 17, 89]) (ATree.leaf 133 1 [2, 7, 19] 2 [2, 3, 11, 67] 1 [2, 5, 29, 61]))) (ATree.node (ATree.leaf 216 12 [3] 1 [5, 7, 31, 43] 1 [13, 37, 97]) (ATree.node (ATree.leaf 265 1 [2, 5, 53] 4 [3, 7, 11, 19] 1 [2, 13, 37, 73]) (ATree.leaf 319 1 [2, 11, 29] 8 [2, 3, 5, 53] 1 [2, 17, 41, 73])))))))

private def rTree : RTree :=
  (RTree.node (RTree.node (RTree.node (RTree.node (RTree.node (RTree.node (RTree.node (RTree.leaf 853 24 305 108 797) (RTree.node (RTree.leaf 883 19 577 362 374) (RTree.leaf 907 29 779 284 237))) (RTree.node (RTree.node (RTree.leaf 991 29 810 428 858) (RTree.leaf 1049 16 411 841 956)) (RTree.node (RTree.leaf 1051 15 227 184 738) (RTree.leaf 1409 10 911 1157 366)))) (RTree.node (RTree.node (RTree.leaf 2441 16 1534 1278 1311) (RTree.node (RTree.leaf 2671 45 910 1724 961) (RTree.leaf 5693 37 329 3053 3744))) (RTree.node (RTree.node (RTree.leaf 6329 14 1432 2573 4494) (RTree.leaf 7639 64 6406 3380 1996)) (RTree.node (RTree.leaf 9679 10 440 3139 6334) (RTree.leaf 9803 20 714 9432 4769))))) (RTree.node (RTree.node (RTree.node (RTree.leaf 11243 24 7980 3086 1723) (RTree.node (RTree.leaf 12281 19 11437 333 10626) (RTree.leaf 12511 25 783 11327 1821))) (RTree.node (RTree.node (RTree.leaf 12641 19 2851 3831 11399) (RTree.leaf 12973 24 1116 570 1367)) (RTree.node (RTree.leaf 13093 19 2066 413 11632) (RTree.leaf 14321 29 9988 896 7094)))) (RTree.node (RTree.node (RTree.leaf 16229 15 10454 1990 5978) (RTree.node (RTree.leaf 18211 10 6773 8605 3671) (RTree.leaf 19237 20 2531 11330 9174))) (RTree.node (RTree.node (RTree.leaf 31481 14 7471 4807 2327) (RTree.leaf 34721 10 19734 4677 28864)) (RTree.node (RTree.leaf 36749 15 1050 12106 17269) (RTree.leaf 36919 16 32930 27262 33000)))))) (RTree.node (RTree.node (RTree.node (RTree.node (RTree.leaf 37951 19 1185 31091 25233) (RTree.node (RTree.leaf 43721 16 35019 29304 32111) (RTree.leaf 44839 16 1179 24566 11843))) (RTree.node (RTree.node (RTree.leaf 49891 15 41931 22411 11677) (RTree.leaf 54577 25 39482 37370 44693)) (RTree.node (RTree.leaf 54631 14 19903 2665 45270) (RTree.leaf 56431 33 11238 9002 21414)))) (RTree.node (RTree.node (RTree.leaf 57173 14 3642 31357 43504) (RTree.node (RTree.leaf 57881 19 45155 25274 13766) (RTree.leaf 67427 26 31323 56487 13110))) (RTree.node (RTree.node (RTree.leaf 67709 51 12974 52861 38773) (RTree.leaf 71011 33 56678 15520 6158)) (RTree.node (RTree.leaf 71849 16 53954 30081 49373) (RTree.leaf 75533 39 36625 19303 50049))))) (RTree.node (RTree.node (RTree.node (RTree.leaf 75979 15 30447 37174 19896) (RTree.node (RTree.leaf 76541 10 13891 35262 19773) (RTree.leaf 77491 10 12041 13529 25737))) (RTree.node (RTree.node (RTree.leaf 77719 14 15817 5072 52728) (RTree.leaf 79301 28 30179 53003 3020)) (RTree.node (RTree.leaf 86927 16 49504 54870 79802) (RTree.leaf 89387 20 46781 30883 87496)))) (RTree.node (RTree.node (RTree.node (RTree.leaf 97463 35 1899 75800 50749) (RTree.leaf 97771 28 8361 31348 12354)) (RTree.node (RTree.leaf 105761 20 11081 17504 20005) (RTree.leaf 105929 19 25099 21382 31741))) (RTree.node (RTree.node (RTree.leaf 109541 39 101280 63560 75294) (RTree.leaf 110237 14 103147 4947 46134)) (RTree.node (RTree.leaf 113723 15 9733 13569 83854) (RTree.leaf 125539 10 51879 56316 106989))))))) (RTree.node (RTree.node (RTree.node (RTree.node (RTree.node (RTree.leaf 127529 16 98044 19383 27421) (RTree.node (RTree.leaf 134707 14 119384 73536 130754) (RTree.leaf 138587 20 72335 33059 115915))) (RTree.node (RTree.node (RTree.leaf 139493 19 13120 84504 86818) (RTree.leaf 141067 14 15895 5011 52695)) (RTree.node (RTree.leaf 144167 26 11862 16318 58591) (RTree.leaf 145687 14 67342 6589 125573)))) (RTree.node (RTree.node (RTree.leaf 147571 28 55937 130089 110998) (RTree.node (RTree.leaf 147881 19 46188 79132 140514) (RTree.leaf 150989 10 34583 53547 70051))) (RTree.node (RTree.node (RTree.leaf 154027 44 75061 93902 10968) (RTree.leaf 162079 33 113231 116704 32172)) (RTree.node (RTree.leaf 162997 19 48208 13101 73095) (RTree.leaf 175781 29 79834 22613 23546))))) (RTree.node (RTree.node (RTree.node (RTree.leaf 184351 14 11735 11672 171811) (RTree.node (RTree.leaf 185309 37 159995 75515 70306) (RTree.leaf 187111 19 51395 106371 38537))) (RTree.node (RTree.node (RTree.leaf 194309 37 69467 39338 93819) (RTree.leaf 194911 10 65559 42454 163903)) (RTree.node (RTree.leaf 196159 10 127690 184119 120139) (RTree.leaf 200437 54 72334 125482 192892)))) (RTree.node (RTree.node (RTree.node (RTree.leaf 201337 24 189906 46408 29601) (RTree.leaf 211657 16 56966 190211 186665)) (RTree.node (RTree.leaf 215843 56 20860 43339 82442) (RTree.leaf 217121 16 138083 145742 147309))) (RTree.node (RTree.node (RTree.leaf 218137 25 21621 46049 39360) (RTree.leaf 219871 16 139509 163425 188651)) (RTree.node (RTree.leaf 221201 20 165783 98235 99281) (RTree.leaf 223361 20 16433 191300 198073)))))) (RTree.node (RTree.node (RTree.node (RTree.node (RTree.leaf 230467 14 145682 14458 30559) (RTree.node (RTree.leaf 233071 20 9160 18890 227939) (RTree.leaf 247421 35 14339 129538 49816))) (RTree.node (RTree.node (RTree.leaf 248441 14 110015 1221 190562) (RTree.leaf 250727 29 132261 153917 139524)) (RTree.node (RTree.leaf 252101 10 236415 24064 39979) (RTree.leaf 268883 20 147931 175807 155845)))) (RTree.node (RTree.node (RTree.leaf 275309 10 250233 28026 31530) (RTree.node (RTree.leaf 278501 28 70101 33096 134073) (RTree.leaf 284369 45 270070 120561 190433))) (RTree.node (RTree.node (RTree.leaf 293791 37 138934 227604 151675) (RTree.leaf 298709 10 179116 2045 133176)) (RTree.node (RTree.leaf 300929 16 190031 289305 238846) (RTree.leaf 308899 40 47665 192111 41132))))) (RTree.node (RTree.node (RTree.node (RTree.leaf 319829 15 266735 247653 262853) (RTree.node (RTree.leaf 321617 29 190765 54608 98343) (RTree.leaf 321821 15 94372 279532 1794))) (RTree.node (RTree.node (RTree.leaf 335719 10 149466 128533 38976) (RTree.leaf 338851 10 161302 30945 147384)) (RTree.node (RTree.leaf 344599 10 195925 102612 280829) (RTree.leaf 345701 10 57836 295376 138045)))) (RTree.node (RTree.node (RTree.node (RTree.leaf 354391 20 286945 266370 103179) (RTree.leaf 355361 16 188805 56380 350592)) (RTree.node (RTree.leaf 380141 10 361851 74644 155542) (RTree.leaf 400721 16 117465 54488 362325))) (RTree.node (RTree.node (RTree.leaf 412651 35 88753 278703 280705) (RTree.leaf 418351 10 247494 399142 299029)) (RTree.node (RTree.leaf 420317 14 173857 118481 24975) (RTree.leaf 424829 10 311253 85357 110472)))))))) (RTree.node (RTree.node (RTree.node (RTree.node (RTree.node (RTree.node (RTree.leaf 429509 52 406543 359676 411693) (RTree.node (RTree.leaf 436171 28 1868 111202 249619) (RTree.leaf 441523 20 281074 308446 39896))) (RTree.node (RTree.node (RTree.leaf 454417 24 73992 34878 435446) (RTree.leaf 455011 10 250368 68399 13287)) (RTree.node (RTree.leaf 455431 25 216839 97404 237765) (RTree.leaf 457229 35 418086 335056 122100)))) (RTree.node (RTree.node (RTree.leaf 458363 19 160890 28427 233056) (RTree.node (RTree.leaf 462827 15 199138 364534 294981) (RTree.leaf 468821 10 132771 48445 234068))) (RTree.node (RTree.node (RTree.leaf 473173 20 143942 123745 153629) (RTree.leaf 473861 10 206789 76127 62259)) (RTree.node (RTree.leaf 477329 25 372936 283579 434880) (RTree.leaf 481769 14 222808 19888 253051))))) (RTree.node (RTree.node (RTree.node (RTree.leaf 482441 10 92606 179613 454832) (RTree.node (RTree.leaf 483733 15 102554 226233 386745) (RTree.leaf 486667 39 187234 294677 137120))) (RTree.node (RTree.node (RTree.leaf 490121 14 48382 397347 226495) (RTree.leaf 509123 45 481332 373215 488778)) (RTree.node (RTree.leaf 509963 20 261709 463359 397232) (RTree.leaf 523829 10 70484 495854 423367)))) (RTree.node (RTree.node (RTree.node (RTree.leaf 527441 20 474624 306200 354839) (RTree.leaf 529709 10 325474 105505 218949)) (RTree.node (RTree.leaf 534341 58 406068 156161 463127) (RTree.leaf 536491 10 137871 407373 310282))) (RTree.node (RTree.node (RTree.leaf 553757 14 217118 199229 419802) (RTree.leaf 555209 14 388721 339388 199814)) (RTree.node (RTree.leaf 568349 10 444360 293895 168026) (RTree.leaf 568493 14 175095 223140 554529)))))) (RTree.node (RTree.node (RTree.node (RTree.node (RTree.leaf 576701 10 314495 364603 85311) (RTree.node (RTree.leaf 577169 25 403942 499570 308717) (RTree.leaf 577349 10 553611 87908 380631))) (RTree.node (RTree.node (RTree.leaf 583459 15 158955 348618 555897) (RTree.leaf 586147 19 369583 122324 113115)) (RTree.node (RTree.leaf 588767 26 87796 549439 247642) (RTree.leaf 590959 14 359464 459159 425159)))) (RTree.node (RTree.node (RTree.leaf 592517 14 260940 313406 307734) (RTree.node (RTree.leaf 593597 14 113170 279670 528463) (RTree.leaf 594857 14 131948 6073 365139))) (RTree.node (RTree.node (RTree.leaf 599419 10 362573 15829 5583) (RTree.leaf 605599 19 537806 181246 94230)) (RTree.node (RTree.leaf 615259 10 150708 444238 341182) (RTree.leaf 621941 10 518992 411323 415803))))) (RTree.node (RTree.node (RTree.node (RTree.leaf 626363 19 403435 453036 509582) (RTree.node (RTree.leaf 626959 33 281573 161775 401615) (RTree.leaf 628051 10 66664 537849 569551))) (RTree.node (RTree.node (RTree.leaf 628547 20 94351 138753 517189) (RTree.leaf 629429 15 248047 89101 310889)) (RTree.node (RTree.leaf 631181 15 366158 551925 295007) (RTree.leaf 637349 15 256285 263831 378594)))) (RTree.node (RTree.node (RTree.node (RTree.leaf 653789 10 115059 167899 11856) (RTree.leaf 655289 16 141808 84982 563676)) (RTree.node (RTree.leaf 661481 20 257532 420836 117588) (RTree.leaf 671249 19 146042 325253 73239))) (RTree.node (RTree.node (RTree.leaf 672283 33 623019 127369 197264) (RTree.leaf 678211 10 309841 330478 496876)) (RTree.node (RTree.leaf 685339 10 97669 185915 542190) (RTree.leaf 685781 37 459920 288277 571795))))))) (RTree.node (RTree.node (RTree.node (RTree.node (RTree.node (RTree.leaf 697063 51 543230 70706 337913) (RTree.node (RTree.leaf 707723 37 315047 696722 625305) (RTree.leaf 725731 37 611548 82079 408937))) (RTree.node (RTree.node (RTree.leaf 729749 10 689463 266601 452735) (RTree.leaf 735557 14 219678 156968 476169)) (RTree.node (RTree.leaf 736951 14 71680 275759 524712) (RTree.leaf 761671 20 682492 487040 411922)))) (RTree.node (RTree.node (RTree.leaf 764021 35 480659 586481 283929) (RTree.node (RTree.leaf 768979 40 97377 652994 197220) (RTree.leaf 769541 10 266304 237907 144091))) (RTree.node (RTree.node (RTree.leaf 778363 14 76461 406909 519497) (RTree.leaf 788317 15 674413 428970 37354)) (RTree.node (RTree.leaf 795979 35 642792 452891 21505) (RTree.leaf 800011 15 162307 761116 554933))))) (RTree.node (RTree.node (RTree.node (RTree.leaf 806791 14 679485 48487 441214) (RTree.node (RTree.leaf 811819 10 331639 510021 157006) (RTree.leaf 816329 25 325306 59522 1278))) (RTree.node (RTree.node (RTree.leaf 820711 14 632993 250632 577501) (RTree.leaf 828809 20 815902 504433 632049)) (RTree.node (RTree.leaf 832709 10 241784 43477 98684) (RTree.leaf 837073 26 488216 725176 443846)))) (RTree.node (RTree.node (RTree.node (RTree.leaf 843397 20 523398 727428 684756) (RTree.leaf 847361 14 161278 590844 260109)) (RTree.node (RTree.leaf 852253 19 531818 108966 688099) (RTree.leaf 853049 14 79944 626321 258141))) (RTree.node (RTree.node (RTree.leaf 856853 14 687882 22158 494300) (RTree.leaf 859051 35 239454 602429 710024)) (RTree.node (RTree.leaf 863693 48 681282 649585 573962) (RTree.leaf 866119 16 826547 495827 530333)))))) (RTree.node (RTree.node (RTree.node (RTree.node (RTree.leaf 870641 28 108947 79026 149363) (RTree.node (RTree.leaf 873979 15 251662 146685 2290) (RTree.leaf 883111 14 765636 859505 571779))) (RTree.node (RTree.node (RTree.leaf 895529 16 67189 679981 702129) (RTree.leaf 896069 15 393514 521914 281821)) (RTree.node (RTree.leaf 897907 14 797071 701543 14557) (RTree.leaf 901781 28 37663 897752 95204)))) (RTree.node (RTree.node (RTree.leaf 903613 20 704568 117481 220175) (RTree.node (RTree.leaf 904643 24 654267 35166 702321) (RTree.leaf 908573 14 135996 152084 186492))) (RTree.node (RTree.node (RTree.leaf 910661 10 671335 890621 529803) (RTree.leaf 911173 26 139926 298574 672567)) (RTree.node (RTree.leaf 911201 10 618690 732970 354889) (RTree.leaf 913067 15 660642 871023 833567))))) (RTree.node (RTree.node (RTree.node (RTree.leaf 914867 15 514509 300690 546714) (RTree.node (RTree.leaf 923347 19 463267 237576 814306) (RTree.leaf 924557 14 653490 576973 835871))) (RTree.node (RTree.node (RTree.leaf 934547 24 304552 521906 154400) (RTree.leaf 935687 16 186043 57699 694563)) (RTree.node (RTree.leaf 938251 14 256708 732155 345361) (RTree.leaf 955613 14 50767 828467 894128)))) (RTree.node (RTree.node (RTree.node (RTree.leaf 962119 36 261861 268133 613317) (RTree.leaf 963019 10 261772 305028 446486)) (RTree.node (RTree.leaf 980773 15 369341 444667 836676) (RTree.leaf 982453 26 913439 595684 957319))) (RTree.node (RTree.node (RTree.leaf 984211 15 317566 210020 119729) (RTree.leaf 991127 16 612089 223745 168057)) (RTree.node (RTree.leaf 998243 24 542451 207536 319970) (RTree.leaf 998681 36 628562 166821 816705)))))))))

private theorem aTree_ok : aTreeValid aTree = true := by decide
private theorem rTree_ok : rTreeValid rTree = true := by decide

private def coveredMask : ℕ := aTreeMask aTree
private def remMask : ℕ := rTreeMask rTree

private theorem all_primes_covered :
    (((primeMask &&& hiMask) &&& (allMask ^^^ coveredMask)) &&& (allMask ^^^ remMask)) == 0 := by
  decide

end A344620H1

theorem OMA.solution : OMA.R_oeis_a344620_R1.H1 := by
  intro p hp hlo hhi
  have hpN : p < A344620H1.N := by unfold A344620H1.N; omega
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  cases hc : A344620H1.coveredMask.testBit p
  · have hpm : A344620H1.primeMask.testBit p = true := A344620H1.primeMask_of_prime p hp hpN
    have hall : A344620H1.allMask.testBit p = true := by
      unfold A344620H1.allMask
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hpN
    have hhiM : A344620H1.hiMask.testBit p = true := by
      unfold A344620H1.hiMask
      rw [Nat.testBit_xor, hall]
      have hnotlt : ((1 <<< 829) - 1).testBit p = false := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
        exact decide_eq_false (by omega)
      rw [hnotlt]; rfl
    have hzero : (((A344620H1.primeMask &&& A344620H1.hiMask) &&&
        (A344620H1.allMask ^^^ A344620H1.coveredMask)) &&&
        (A344620H1.allMask ^^^ A344620H1.remMask)) = 0 :=
      beq_iff_eq.mp A344620H1.all_primes_covered
    have hbit0 : ((((A344620H1.primeMask &&& A344620H1.hiMask) &&&
        (A344620H1.allMask ^^^ A344620H1.coveredMask)) &&&
        (A344620H1.allMask ^^^ A344620H1.remMask))).testBit p = false := by
      rw [hzero]; simp
    simp only [Nat.testBit_and, Nat.testBit_xor, hpm, hhiM, hall, hc, Bool.and_true, Bool.true_and,
      Bool.xor_false] at hbit0
    have hrem : A344620H1.remMask.testBit p = true := by
      cases hr : A344620H1.remMask.testBit p
      · rw [hr] at hbit0; simp at hbit0
      · rfl
    exact A344620H1.rTreeMask_sound A344620H1.rTree A344620H1.rTree_ok p hp hrem
  · exact A344620H1.aTreeMask_sound A344620H1.aTree A344620H1.aTree_ok p hp hpN hodd hc
