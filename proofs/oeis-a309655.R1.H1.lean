import OMAReductions.R_oeis_a309655_R1
import Mathlib

/-! Exact first crossings of doubled prime-prefix sums through index 1000. -/


namespace PrimePrefixZero

open OMA.S_oeis_a309655

/-- The primes strictly below the given bound, in increasing order. -/
def primeList (B : ℕ) : List ℕ :=
  (List.range B).filter (fun p => decide p.Prime)

private theorem primeList_succ (B : ℕ) :
    primeList (B + 1) = primeList B ++ (if B.Prime then [B] else []) := by
  rw [primeList, List.range_succ, List.filter_append]
  by_cases hp : B.Prime <;> simp [primeList, hp]

private theorem primeList_eq_ofFn (B : ℕ) :
    primeList B =
      List.ofFn (fun i : Fin (Nat.count Nat.Prime B) => Nat.nth Nat.Prime i.val) := by
  induction B with
  | zero => simp [primeList]
  | succ B ih =>
    rw [primeList_succ, Nat.count_succ]
    by_cases hp : B.Prime
    · simp only [if_pos hp, List.ofFn_succ', List.concat_eq_append, Fin.val_cast,
        Fin.val_castSucc, Fin.val_last, Nat.nth_count hp, ih]
    · simpa only [if_neg hp, Nat.add_zero, List.append_nil, Fin.val_cast] using ih

private theorem sum_take_primeList (B n : ℕ) (hn : n ≤ (primeList B).length) :
    ((primeList B).take n).sum = S n := by
  rw [primeList_eq_ofFn]
  have hcount : n ≤ Nat.count Nat.Prime B := by
    simpa only [primeList_eq_ofFn, List.length_ofFn] using hn
  clear hn
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have hi : n < (List.ofFn (fun i : Fin (Nat.count Nat.Prime B) =>
      Nat.nth Nat.Prime i.val)).length := by
      rw [List.length_ofFn]
      omega
    rw [List.sum_take_succ _ _ hi, ih (by omega)]
    simp only [List.getElem_ofFn, S, Finset.sum_range_succ]

private def prefixSums (s : ℕ) : List ℕ → List ℕ
  | [] => [s]
  | x :: xs => s :: prefixSums (s + x) xs

/-- The array of all initial sums, starting with the empty sum. -/
def prefixFromList (xs : List ℕ) : Array ℕ :=
  (prefixSums 0 xs).toArray

private theorem prefixSums_length (s : ℕ) (xs : List ℕ) :
    (prefixSums s xs).length = xs.length + 1 := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [prefixSums, List.length_cons, ih]

private theorem get_prefixSums (s : ℕ) (xs : List ℕ) (n : ℕ) (hn : n ≤ xs.length) :
    (prefixSums s xs)[n]'(by rw [prefixSums_length]; omega) = s + (xs.take n).sum := by
  induction xs generalizing s n with
  | nil =>
    have hn0 : n = 0 := by simpa using hn
    subst n
    simp [prefixSums]
  | cons x xs ih =>
    cases n with
    | zero => simp [prefixSums]
    | succ n =>
      have hn' : n ≤ xs.length := by
        simp only [List.length_cons] at hn
        omega
      change (prefixSums (s + x) xs)[n]'(by rw [prefixSums_length]; omega) =
        s + ((x :: xs).take (n + 1)).sum
      rw [ih (s + x) n hn']
      simp [Nat.add_assoc]

theorem prefixFromList_get (xs : List ℕ) (n : ℕ) (hn : n ≤ xs.length) :
    (prefixFromList xs)[n]! = (xs.take n).sum := by
  have hindex : n < (prefixFromList xs).size := by
    simp only [prefixFromList, List.size_toArray, prefixSums_length]
    omega
  rw [getElem!_pos (prefixFromList xs) n hindex]
  simpa only [prefixFromList, List.getElem_toArray, zero_add] using get_prefixSums 0 xs n hn

theorem sum_eq_prefixFromList (B n : ℕ) (xs : List ℕ)
    (hxs : xs = primeList B) (hn : n ≤ xs.length) :
    S n = (prefixFromList xs)[n]! := by
  subst xs
  rw [prefixFromList_get _ _ hn, sum_take_primeList B n hn]

end PrimePrefixZero

namespace PrimePrefixZero

open OMA.S_oeis_a309655

theorem sum_add_following (n m : ℕ) : S (n + m) = S n + F n m :=
  Finset.sum_range_add (Nat.nth Nat.Prime) n m

theorem strictMono_prefix_sum : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [S, Finset.sum_range_succ]
  have hp := (Nat.prime_nth_prime n).pos
  omega

theorem zero_iff_double_prefix (n : ℕ) : a n = 0 ↔ ∃ k : ℕ, n ≤ k ∧ S k = 2 * S n := by
  constructor
  · intro hzero
    have hex : ({d : ℕ | ∃ m : ℕ, F n m + d = S n} : Set ℕ).Nonempty :=
      ⟨S n, 0, by simp [F]⟩
    have hmem : a n ∈ {d : ℕ | ∃ m : ℕ, F n m + d = S n} := Nat.sInf_mem hex
    rw [hzero] at hmem
    obtain ⟨m, hm⟩ := hmem
    refine ⟨n + m, by omega, ?_⟩
    rw [sum_add_following]
    omega
  · rintro ⟨k, hnk, hk⟩
    have hsplit := sum_add_following n (k - n)
    rw [Nat.add_sub_of_le hnk] at hsplit
    have hmem : (0 : ℕ) ∈ {d : ℕ | ∃ m : ℕ, F n m + d = S n} := ⟨k - n, by omega⟩
    have hmin : a n ≤ 0 := Nat.sInf_le hmem
    omega

/-- A row that brackets the first crossing decides whether the target prefix sum is attained. -/
theorem zero_iff_crossing {n k : ℕ} (hnk : n ≤ k) (hcross : 2 * S n ≤ S k)
    (hprev : k = n ∨ S (k - 1) < 2 * S n) : a n = 0 ↔ S k = 2 * S n := by
  rw [zero_iff_double_prefix]
  constructor
  · rintro ⟨j, hnj, hj⟩
    have hkj : k ≤ j := by
      rcases hprev with rfl | hprev
      · exact hnj
      · by_contra h
        have hsub : j ≤ k - 1 := by omega
        have hle := strictMono_prefix_sum.monotone hsub
        omega
    have hle := strictMono_prefix_sum.monotone hkj
    omega
  · intro hk
    exact ⟨k, hnk, hk⟩

end PrimePrefixZero

namespace PrimePrefixZero

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
   47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem smallPrimes_checked :
    ∀ q : Fin 108, q.val.Prime ↔ q.val ∈ smallPrimes := by
  decide +kernel

private theorem smallPrimes_lt {q : ℕ} (hq : q ∈ smallPrimes) : q < 108 := by
  have h : smallPrimes.all (fun p => decide (p < 108)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h q hq)

/-- Primality by trial division by the primes below 108. -/
def smallPrimeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all (fun q => decide (n ≤ q) || decide (n % q ≠ 0))

theorem decide_prime_eq_smallPrimeTest (n : ℕ) (hn : n < 11471) :
    decide n.Prime = smallPrimeTest n := by
  have characterization : n.Prime ↔ smallPrimeTest n = true := by
    unfold smallPrimeTest
    rw [Bool.and_eq_true_iff, List.all_eq_true]
    constructor
    · intro hp
      refine ⟨decide_eq_true hp.two_le, ?_⟩
      intro q hq
      have hqprime := (smallPrimes_checked ⟨q, smallPrimes_lt hq⟩).mpr hq
      by_cases h : n ≤ q
      · simp [h]
      · have hd : ¬ q ∣ n := (Nat.prime_def_lt'.mp hp).2 q hqprime.two_le (by omega)
        have hmod : n % q ≠ 0 := fun he => hd (Nat.dvd_of_mod_eq_zero he)
        simp [hmod]
    · rintro ⟨hsize, htests⟩
      have hn2 : 2 ≤ n := of_decide_eq_true hsize
      by_contra hnp
      have hfacPrime : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hfacLT : n.minFac < n := (Nat.not_prime_iff_minFac_lt hn2).mp hnp
      have hfacSq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      have hfacBound : n.minFac < 108 := by
        by_contra! h
        have hn108 : n < 108 ^ 2 := hn.trans (by decide)
        exact hn108.not_ge ((Nat.pow_le_pow_left h 2).trans hfacSq)
      have hfacMem := (smallPrimes_checked ⟨n.minFac, hfacBound⟩).mp hfacPrime
      have hpass := htests n.minFac hfacMem
      have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
      simp [show ¬ n ≤ n.minFac from not_le_of_gt hfacLT, hmod] at hpass
  have decide_bool (b : Bool) : decide (b = true) = b := by cases b <;> decide
  exact (decide_eq_decide.mpr characterization).trans (decide_bool (smallPrimeTest n))

end PrimePrefixZero

namespace PrimePrefixZero

private theorem filtered_range_append (start left right : ℕ) :
    (List.range' start left).filter smallPrimeTest ++
      (List.range' (start + left) right).filter smallPrimeTest =
      (List.range' start (left + right)).filter smallPrimeTest :=
  (List.filter_append (p := smallPrimeTest)
    (List.range' start left) (List.range' (start + left) right)).symm.trans
    (congrArg (List.filter smallPrimeTest)
      (List.range'_append_1 (s := start) (m := left) (n := right)))

private def block_00000_00096 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
   41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_00000_00096_eq :
    block_00000_00096 = (List.range' 0 96).filter smallPrimeTest := by
  decide +kernel

private def block_00096_00192 : List ℕ :=
  [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_00096_00192_eq :
    block_00096_00192 = (List.range' 96 96).filter smallPrimeTest := by
  decide +kernel

private def block_00192_00288 : List ℕ :=
  [193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
   263, 269, 271, 277, 281, 283]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_00192_00288_eq :
    block_00192_00288 = (List.range' 192 96).filter smallPrimeTest := by
  decide +kernel

private def block_00288_00384 : List ℕ :=
  [293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
   373, 379, 383]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_00288_00384_eq :
    block_00288_00384 = (List.range' 288 96).filter smallPrimeTest := by
  decide +kernel

private def block_00384_00480 : List ℕ :=
  [389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
   461, 463, 467, 479]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_00384_00480_eq :
    block_00384_00480 = (List.range' 384 96).filter smallPrimeTest := by
  decide +kernel

private def block_00480_00576 : List ℕ :=
  [487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569,
   571]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_00480_00576_eq :
    block_00480_00576 = (List.range' 480 96).filter smallPrimeTest := by
  decide +kernel

private def block_00576_00672 : List ℕ :=
  [577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643,
   647, 653, 659, 661]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_00576_00672_eq :
    block_00576_00672 = (List.range' 576 96).filter smallPrimeTest := by
  decide +kernel

private def block_00672_00768 : List ℕ :=
  [673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751,
   757, 761]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_00672_00768_eq :
    block_00672_00768 = (List.range' 672 96).filter smallPrimeTest := by
  decide +kernel

private def block_00768_00864 : List ℕ :=
  [769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853,
   857, 859, 863]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_00768_00864_eq :
    block_00768_00864 = (List.range' 768 96).filter smallPrimeTest := by
  decide +kernel

private def block_00864_00960 : List ℕ :=
  [877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_00864_00960_eq :
    block_00864_00960 = (List.range' 864 96).filter smallPrimeTest := by
  decide +kernel

private def block_00960_01056 : List ℕ :=
  [967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033,
   1039, 1049, 1051]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_00960_01056_eq :
    block_00960_01056 = (List.range' 960 96).filter smallPrimeTest := by
  decide +kernel

private def block_01056_01152 : List ℕ :=
  [1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129,
   1151]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_01056_01152_eq :
    block_01056_01152 = (List.range' 1056 96).filter smallPrimeTest := by
  decide +kernel

private def block_01152_01248 : List ℕ :=
  [1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231,
   1237]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_01152_01248_eq :
    block_01152_01248 = (List.range' 1152 96).filter smallPrimeTest := by
  decide +kernel

private def block_01248_01344 : List ℕ :=
  [1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319,
   1321, 1327]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_01248_01344_eq :
    block_01248_01344 = (List.range' 1248 96).filter smallPrimeTest := by
  decide +kernel

private def block_01344_01440 : List ℕ :=
  [1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_01344_01440_eq :
    block_01344_01440 = (List.range' 1344 96).filter smallPrimeTest := by
  decide +kernel

private def block_01440_01536 : List ℕ :=
  [1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
   1523, 1531]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_01440_01536_eq :
    block_01440_01536 = (List.range' 1440 96).filter smallPrimeTest := by
  decide +kernel

private def block_01536_01632 : List ℕ :=
  [1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609,
   1613, 1619, 1621, 1627]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_01536_01632_eq :
    block_01536_01632 = (List.range' 1536 96).filter smallPrimeTest := by
  decide +kernel

private def block_01632_01728 : List ℕ :=
  [1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_01632_01728_eq :
    block_01632_01728 = (List.range' 1632 96).filter smallPrimeTest := by
  decide +kernel

private def block_01728_01824 : List ℕ :=
  [1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_01728_01824_eq :
    block_01728_01824 = (List.range' 1728 96).filter smallPrimeTest := by
  decide +kernel

private def block_01824_01920 : List ℕ :=
  [1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_01824_01920_eq :
    block_01824_01920 = (List.range' 1824 96).filter smallPrimeTest := by
  decide +kernel

private def block_01920_02016 : List ℕ :=
  [1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_01920_02016_eq :
    block_01920_02016 = (List.range' 1920 96).filter smallPrimeTest := by
  decide +kernel

private def block_02016_02112 : List ℕ :=
  [2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099,
   2111]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_02016_02112_eq :
    block_02016_02112 = (List.range' 2016 96).filter smallPrimeTest := by
  decide +kernel

private def block_02112_02208 : List ℕ :=
  [2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_02112_02208_eq :
    block_02112_02208 = (List.range' 2112 96).filter smallPrimeTest := by
  decide +kernel

private def block_02208_02304 : List ℕ :=
  [2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293,
   2297]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_02208_02304_eq :
    block_02208_02304 = (List.range' 2208 96).filter smallPrimeTest := by
  decide +kernel

private def block_02304_02400 : List ℕ :=
  [2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383,
   2389, 2393, 2399]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_02304_02400_eq :
    block_02304_02400 = (List.range' 2304 96).filter smallPrimeTest := by
  decide +kernel

private def block_02400_02496 : List ℕ :=
  [2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_02400_02496_eq :
    block_02400_02496 = (List.range' 2400 96).filter smallPrimeTest := by
  decide +kernel

private def block_02496_02592 : List ℕ :=
  [2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_02496_02592_eq :
    block_02496_02592 = (List.range' 2496 96).filter smallPrimeTest := by
  decide +kernel

private def block_02592_02688 : List ℕ :=
  [2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683,
   2687]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_02592_02688_eq :
    block_02592_02688 = (List.range' 2592 96).filter smallPrimeTest := by
  decide +kernel

private def block_02688_02784 : List ℕ :=
  [2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753,
   2767, 2777]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_02688_02784_eq :
    block_02688_02784 = (List.range' 2688 96).filter smallPrimeTest := by
  decide +kernel

private def block_02784_02880 : List ℕ :=
  [2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861,
   2879]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_02784_02880_eq :
    block_02784_02880 = (List.range' 2784 96).filter smallPrimeTest := by
  decide +kernel

private def block_02880_02976 : List ℕ :=
  [2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_02880_02976_eq :
    block_02880_02976 = (List.range' 2880 96).filter smallPrimeTest := by
  decide +kernel

private def block_02976_03072 : List ℕ :=
  [2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_02976_03072_eq :
    block_02976_03072 = (List.range' 2976 96).filter smallPrimeTest := by
  decide +kernel

private def block_03072_03168 : List ℕ :=
  [3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_03072_03168_eq :
    block_03072_03168 = (List.range' 3072 96).filter smallPrimeTest := by
  decide +kernel

private def block_03168_03264 : List ℕ :=
  [3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257,
   3259]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_03168_03264_eq :
    block_03168_03264 = (List.range' 3168 96).filter smallPrimeTest := by
  decide +kernel

private def block_03264_03360 : List ℕ :=
  [3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_03264_03360_eq :
    block_03264_03360 = (List.range' 3264 96).filter smallPrimeTest := by
  decide +kernel

private def block_03360_03456 : List ℕ :=
  [3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_03360_03456_eq :
    block_03360_03456 = (List.range' 3360 96).filter smallPrimeTest := by
  decide +kernel

private def block_03456_03552 : List ℕ :=
  [3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533,
   3539, 3541, 3547]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_03456_03552_eq :
    block_03456_03552 = (List.range' 3456 96).filter smallPrimeTest := by
  decide +kernel

private def block_03552_03648 : List ℕ :=
  [3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637,
   3643]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_03552_03648_eq :
    block_03552_03648 = (List.range' 3552 96).filter smallPrimeTest := by
  decide +kernel

private def block_03648_03744 : List ℕ :=
  [3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_03648_03744_eq :
    block_03648_03744 = (List.range' 3648 96).filter smallPrimeTest := by
  decide +kernel

private def block_03744_03840 : List ℕ :=
  [3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_03744_03840_eq :
    block_03744_03840 = (List.range' 3744 96).filter smallPrimeTest := by
  decide +kernel

private def block_03840_03936 : List ℕ :=
  [3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923,
   3929, 3931]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_03840_03936_eq :
    block_03840_03936 = (List.range' 3840 96).filter smallPrimeTest := by
  decide +kernel

private def block_03936_04032 : List ℕ :=
  [3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_03936_04032_eq :
    block_03936_04032 = (List.range' 3936 96).filter smallPrimeTest := by
  decide +kernel

private def block_04032_04128 : List ℕ :=
  [4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_04032_04128_eq :
    block_04032_04128 = (List.range' 4032 96).filter smallPrimeTest := by
  decide +kernel

private def block_04128_04224 : List ℕ :=
  [4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_04128_04224_eq :
    block_04128_04224 = (List.range' 4128 96).filter smallPrimeTest := by
  decide +kernel

private def block_04224_04320 : List ℕ :=
  [4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_04224_04320_eq :
    block_04224_04320 = (List.range' 4224 96).filter smallPrimeTest := by
  decide +kernel

private def block_04320_04416 : List ℕ :=
  [4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_04320_04416_eq :
    block_04320_04416 = (List.range' 4320 96).filter smallPrimeTest := by
  decide +kernel

private def block_04416_04512 : List ℕ :=
  [4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_04416_04512_eq :
    block_04416_04512 = (List.range' 4416 96).filter smallPrimeTest := by
  decide +kernel

private def block_04512_04608 : List ℕ :=
  [4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_04512_04608_eq :
    block_04512_04608 = (List.range' 4512 96).filter smallPrimeTest := by
  decide +kernel

private def block_04608_04704 : List ℕ :=
  [4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_04608_04704_eq :
    block_04608_04704 = (List.range' 4608 96).filter smallPrimeTest := by
  decide +kernel

private def block_04704_04800 : List ℕ :=
  [4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_04704_04800_eq :
    block_04704_04800 = (List.range' 4704 96).filter smallPrimeTest := by
  decide +kernel

private def block_04800_04896 : List ℕ :=
  [4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_04800_04896_eq :
    block_04800_04896 = (List.range' 4800 96).filter smallPrimeTest := by
  decide +kernel

private def block_04896_04992 : List ℕ :=
  [4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973,
   4987]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_04896_04992_eq :
    block_04896_04992 = (List.range' 4896 96).filter smallPrimeTest := by
  decide +kernel

private def block_04992_05088 : List ℕ :=
  [4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081,
   5087]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_04992_05088_eq :
    block_04992_05088 = (List.range' 4992 96).filter smallPrimeTest := by
  decide +kernel

private def block_05088_05184 : List ℕ :=
  [5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_05088_05184_eq :
    block_05088_05184 = (List.range' 5088 96).filter smallPrimeTest := by
  decide +kernel

private def block_05184_05280 : List ℕ :=
  [5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_05184_05280_eq :
    block_05184_05280 = (List.range' 5184 96).filter smallPrimeTest := by
  decide +kernel

private def block_05280_05376 : List ℕ :=
  [5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_05280_05376_eq :
    block_05280_05376 = (List.range' 5280 96).filter smallPrimeTest := by
  decide +kernel

private def block_05376_05472 : List ℕ :=
  [5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443,
   5449, 5471]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_05376_05472_eq :
    block_05376_05472 = (List.range' 5376 96).filter smallPrimeTest := by
  decide +kernel

private def block_05472_05568 : List ℕ :=
  [5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_05472_05568_eq :
    block_05472_05568 = (List.range' 5472 96).filter smallPrimeTest := by
  decide +kernel

private def block_05568_05664 : List ℕ :=
  [5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_05568_05664_eq :
    block_05568_05664 = (List.range' 5568 96).filter smallPrimeTest := by
  decide +kernel

private def block_05664_05760 : List ℕ :=
  [5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_05664_05760_eq :
    block_05664_05760 = (List.range' 5664 96).filter smallPrimeTest := by
  decide +kernel

private def block_05760_05856 : List ℕ :=
  [5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_05760_05856_eq :
    block_05760_05856 = (List.range' 5760 96).filter smallPrimeTest := by
  decide +kernel

private def block_05856_05952 : List ℕ :=
  [5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_05856_05952_eq :
    block_05856_05952 = (List.range' 5856 96).filter smallPrimeTest := by
  decide +kernel

private def block_05952_06048 : List ℕ :=
  [5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_05952_06048_eq :
    block_05952_06048 = (List.range' 5952 96).filter smallPrimeTest := by
  decide +kernel

private def block_06048_06144 : List ℕ :=
  [6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_06048_06144_eq :
    block_06048_06144 = (List.range' 6048 96).filter smallPrimeTest := by
  decide +kernel

private def block_06144_06240 : List ℕ :=
  [6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_06144_06240_eq :
    block_06144_06240 = (List.range' 6144 96).filter smallPrimeTest := by
  decide +kernel

private def block_06240_06336 : List ℕ :=
  [6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323,
   6329]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_06240_06336_eq :
    block_06240_06336 = (List.range' 6240 96).filter smallPrimeTest := by
  decide +kernel

private def block_06336_06432 : List ℕ :=
  [6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_06336_06432_eq :
    block_06336_06432 = (List.range' 6336 96).filter smallPrimeTest := by
  decide +kernel

private def block_06432_06528 : List ℕ :=
  [6449, 6451, 6469, 6473, 6481, 6491, 6521]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_06432_06528_eq :
    block_06432_06528 = (List.range' 6432 96).filter smallPrimeTest := by
  decide +kernel

private def block_06528_06624 : List ℕ :=
  [6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_06528_06624_eq :
    block_06528_06624 = (List.range' 6528 96).filter smallPrimeTest := by
  decide +kernel

private def block_06624_06720 : List ℕ :=
  [6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_06624_06720_eq :
    block_06624_06720 = (List.range' 6624 96).filter smallPrimeTest := by
  decide +kernel

private def block_06720_06816 : List ℕ :=
  [6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_06720_06816_eq :
    block_06720_06816 = (List.range' 6720 96).filter smallPrimeTest := by
  decide +kernel

private def block_06816_06912 : List ℕ :=
  [6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907,
   6911]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_06816_06912_eq :
    block_06816_06912 = (List.range' 6816 96).filter smallPrimeTest := by
  decide +kernel

private def block_06912_07008 : List ℕ :=
  [6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_06912_07008_eq :
    block_06912_07008 = (List.range' 6912 96).filter smallPrimeTest := by
  decide +kernel

private def block_07008_07104 : List ℕ :=
  [7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_07008_07104_eq :
    block_07008_07104 = (List.range' 7008 96).filter smallPrimeTest := by
  decide +kernel

private def block_07104_07200 : List ℕ :=
  [7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_07104_07200_eq :
    block_07104_07200 = (List.range' 7104 96).filter smallPrimeTest := by
  decide +kernel

private def block_07200_07296 : List ℕ :=
  [7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_07200_07296_eq :
    block_07200_07296 = (List.range' 7200 96).filter smallPrimeTest := by
  decide +kernel

private def block_07296_07392 : List ℕ :=
  [7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_07296_07392_eq :
    block_07296_07392 = (List.range' 7296 96).filter smallPrimeTest := by
  decide +kernel

private def block_07392_07488 : List ℕ :=
  [7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_07392_07488_eq :
    block_07392_07488 = (List.range' 7392 96).filter smallPrimeTest := by
  decide +kernel

private def block_07488_07584 : List ℕ :=
  [7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561,
   7573, 7577, 7583]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_07488_07584_eq :
    block_07488_07584 = (List.range' 7488 96).filter smallPrimeTest := by
  decide +kernel

private def block_07584_07680 : List ℕ :=
  [7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_07584_07680_eq :
    block_07584_07680 = (List.range' 7584 96).filter smallPrimeTest := by
  decide +kernel

private def block_07680_07776 : List ℕ :=
  [7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_07680_07776_eq :
    block_07680_07776 = (List.range' 7680 96).filter smallPrimeTest := by
  decide +kernel

private def block_07776_07872 : List ℕ :=
  [7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_07776_07872_eq :
    block_07776_07872 = (List.range' 7776 96).filter smallPrimeTest := by
  decide +kernel

private def block_07872_07968 : List ℕ :=
  [7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951,
   7963]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_07872_07968_eq :
    block_07872_07968 = (List.range' 7872 96).filter smallPrimeTest := by
  decide +kernel

private def block_07968_08064 : List ℕ :=
  [7993, 8009, 8011, 8017, 8039, 8053, 8059]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_07968_08064_eq :
    block_07968_08064 = (List.range' 7968 96).filter smallPrimeTest := by
  decide +kernel

private def block_08064_08160 : List ℕ :=
  [8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_08064_08160_eq :
    block_08064_08160 = (List.range' 8064 96).filter smallPrimeTest := by
  decide +kernel

private def block_08160_08256 : List ℕ :=
  [8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_08160_08256_eq :
    block_08160_08256 = (List.range' 8160 96).filter smallPrimeTest := by
  decide +kernel

private def block_08256_08352 : List ℕ :=
  [8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_08256_08352_eq :
    block_08256_08352 = (List.range' 8256 96).filter smallPrimeTest := by
  decide +kernel

private def block_08352_08448 : List ℕ :=
  [8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_08352_08448_eq :
    block_08352_08448 = (List.range' 8352 96).filter smallPrimeTest := by
  decide +kernel

private def block_08448_08544 : List ℕ :=
  [8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_08448_08544_eq :
    block_08448_08544 = (List.range' 8448 96).filter smallPrimeTest := by
  decide +kernel

private def block_08544_08640 : List ℕ :=
  [8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_08544_08640_eq :
    block_08544_08640 = (List.range' 8544 96).filter smallPrimeTest := by
  decide +kernel

private def block_08640_08736 : List ℕ :=
  [8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719,
   8731]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_08640_08736_eq :
    block_08640_08736 = (List.range' 8640 96).filter smallPrimeTest := by
  decide +kernel

private def block_08736_08832 : List ℕ :=
  [8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_08736_08832_eq :
    block_08736_08832 = (List.range' 8736 96).filter smallPrimeTest := by
  decide +kernel

private def block_08832_08928 : List ℕ :=
  [8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_08832_08928_eq :
    block_08832_08928 = (List.range' 8832 96).filter smallPrimeTest := by
  decide +kernel

private def block_08928_09024 : List ℕ :=
  [8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_08928_09024_eq :
    block_08928_09024 = (List.range' 8928 96).filter smallPrimeTest := by
  decide +kernel

private def block_09024_09120 : List ℕ :=
  [9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_09024_09120_eq :
    block_09024_09120 = (List.range' 9024 96).filter smallPrimeTest := by
  decide +kernel

private def block_09120_09216 : List ℕ :=
  [9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_09120_09216_eq :
    block_09120_09216 = (List.range' 9120 96).filter smallPrimeTest := by
  decide +kernel

private def block_09216_09312 : List ℕ :=
  [9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_09216_09312_eq :
    block_09216_09312 = (List.range' 9216 96).filter smallPrimeTest := by
  decide +kernel

private def block_09312_09408 : List ℕ :=
  [9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_09312_09408_eq :
    block_09312_09408 = (List.range' 9312 96).filter smallPrimeTest := by
  decide +kernel

private def block_09408_09504 : List ℕ :=
  [9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479,
   9491, 9497]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_09408_09504_eq :
    block_09408_09504 = (List.range' 9408 96).filter smallPrimeTest := by
  decide +kernel

private def block_09504_09600 : List ℕ :=
  [9511, 9521, 9533, 9539, 9547, 9551, 9587]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_09504_09600_eq :
    block_09504_09600 = (List.range' 9504 96).filter smallPrimeTest := by
  decide +kernel

private def block_09600_09696 : List ℕ :=
  [9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_09600_09696_eq :
    block_09600_09696 = (List.range' 9600 96).filter smallPrimeTest := by
  decide +kernel

private def block_09696_09792 : List ℕ :=
  [9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_09696_09792_eq :
    block_09696_09792 = (List.range' 9696 96).filter smallPrimeTest := by
  decide +kernel

private def block_09792_09888 : List ℕ :=
  [9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_09792_09888_eq :
    block_09792_09888 = (List.range' 9792 96).filter smallPrimeTest := by
  decide +kernel

private def block_09888_09984 : List ℕ :=
  [9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_09888_09984_eq :
    block_09888_09984 = (List.range' 9888 96).filter smallPrimeTest := by
  decide +kernel

private def block_09984_10080 : List ℕ :=
  [10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_09984_10080_eq :
    block_09984_10080 = (List.range' 9984 96).filter smallPrimeTest := by
  decide +kernel

private def block_10080_10176 : List ℕ :=
  [10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_10080_10176_eq :
    block_10080_10176 = (List.range' 10080 96).filter smallPrimeTest := by
  decide +kernel

private def block_10176_10272 : List ℕ :=
  [10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_10176_10272_eq :
    block_10176_10272 = (List.range' 10176 96).filter smallPrimeTest := by
  decide +kernel

private def block_10272_10368 : List ℕ :=
  [10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_10272_10368_eq :
    block_10272_10368 = (List.range' 10272 96).filter smallPrimeTest := by
  decide +kernel

private def block_10368_10464 : List ℕ :=
  [10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_10368_10464_eq :
    block_10368_10464 = (List.range' 10368 96).filter smallPrimeTest := by
  decide +kernel

private def block_10464_10560 : List ℕ :=
  [10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_10464_10560_eq :
    block_10464_10560 = (List.range' 10464 96).filter smallPrimeTest := by
  decide +kernel

private def block_10560_10656 : List ℕ :=
  [10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_10560_10656_eq :
    block_10560_10656 = (List.range' 10560 96).filter smallPrimeTest := by
  decide +kernel

private def block_10656_10752 : List ℕ :=
  [10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_10656_10752_eq :
    block_10656_10752 = (List.range' 10656 96).filter smallPrimeTest := by
  decide +kernel

private def block_10752_10848 : List ℕ :=
  [10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_10752_10848_eq :
    block_10752_10848 = (List.range' 10752 96).filter smallPrimeTest := by
  decide +kernel

private def block_10848_10944 : List ℕ :=
  [10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_10848_10944_eq :
    block_10848_10944 = (List.range' 10848 96).filter smallPrimeTest := by
  decide +kernel

private def block_10944_11040 : List ℕ :=
  [10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_10944_11040_eq :
    block_10944_11040 = (List.range' 10944 96).filter smallPrimeTest := by
  decide +kernel

private def block_11040_11136 : List ℕ :=
  [11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_11040_11136_eq :
    block_11040_11136 = (List.range' 11040 96).filter smallPrimeTest := by
  decide +kernel

private def block_11136_11232 : List ℕ :=
  [11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_11136_11232_eq :
    block_11136_11232 = (List.range' 11136 96).filter smallPrimeTest := by
  decide +kernel

private def block_11232_11328 : List ℕ :=
  [11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_11232_11328_eq :
    block_11232_11328 = (List.range' 11232 96).filter smallPrimeTest := by
  decide +kernel

private def block_11328_11424 : List ℕ :=
  [11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_11328_11424_eq :
    block_11328_11424 = (List.range' 11328 96).filter smallPrimeTest := by
  decide +kernel

private def block_11424_11471 : List ℕ :=
  [11437, 11443, 11447, 11467]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem block_11424_11471_eq :
    block_11424_11471 = (List.range' 11424 47).filter smallPrimeTest := by
  decide +kernel

private def joined_00096_00288 : List ℕ := block_00096_00192 ++ block_00192_00288
private theorem joined_00096_00288_eq :
    joined_00096_00288 = (List.range' 96 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_00096_00192_eq block_00192_00288_eq).trans
    (filtered_range_append 96 96 96)

private def joined_00000_00288 : List ℕ := block_00000_00096 ++ joined_00096_00288
private theorem joined_00000_00288_eq :
    joined_00000_00288 = (List.range' 0 288).filter smallPrimeTest :=
  (congrArg₂ List.append block_00000_00096_eq joined_00096_00288_eq).trans
    (filtered_range_append 0 96 192)

private def joined_00288_00480 : List ℕ := block_00288_00384 ++ block_00384_00480
private theorem joined_00288_00480_eq :
    joined_00288_00480 = (List.range' 288 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_00288_00384_eq block_00384_00480_eq).trans
    (filtered_range_append 288 96 96)

private def joined_00480_00672 : List ℕ := block_00480_00576 ++ block_00576_00672
private theorem joined_00480_00672_eq :
    joined_00480_00672 = (List.range' 480 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_00480_00576_eq block_00576_00672_eq).trans
    (filtered_range_append 480 96 96)

private def joined_00288_00672 : List ℕ := joined_00288_00480 ++ joined_00480_00672
private theorem joined_00288_00672_eq :
    joined_00288_00672 = (List.range' 288 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_00288_00480_eq joined_00480_00672_eq).trans
    (filtered_range_append 288 192 192)

private def joined_00000_00672 : List ℕ := joined_00000_00288 ++ joined_00288_00672
private theorem joined_00000_00672_eq :
    joined_00000_00672 = (List.range' 0 672).filter smallPrimeTest :=
  (congrArg₂ List.append joined_00000_00288_eq joined_00288_00672_eq).trans
    (filtered_range_append 0 288 384)

private def joined_00672_00864 : List ℕ := block_00672_00768 ++ block_00768_00864
private theorem joined_00672_00864_eq :
    joined_00672_00864 = (List.range' 672 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_00672_00768_eq block_00768_00864_eq).trans
    (filtered_range_append 672 96 96)

private def joined_00864_01056 : List ℕ := block_00864_00960 ++ block_00960_01056
private theorem joined_00864_01056_eq :
    joined_00864_01056 = (List.range' 864 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_00864_00960_eq block_00960_01056_eq).trans
    (filtered_range_append 864 96 96)

private def joined_00672_01056 : List ℕ := joined_00672_00864 ++ joined_00864_01056
private theorem joined_00672_01056_eq :
    joined_00672_01056 = (List.range' 672 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_00672_00864_eq joined_00864_01056_eq).trans
    (filtered_range_append 672 192 192)

private def joined_01056_01248 : List ℕ := block_01056_01152 ++ block_01152_01248
private theorem joined_01056_01248_eq :
    joined_01056_01248 = (List.range' 1056 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_01056_01152_eq block_01152_01248_eq).trans
    (filtered_range_append 1056 96 96)

private def joined_01248_01440 : List ℕ := block_01248_01344 ++ block_01344_01440
private theorem joined_01248_01440_eq :
    joined_01248_01440 = (List.range' 1248 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_01248_01344_eq block_01344_01440_eq).trans
    (filtered_range_append 1248 96 96)

private def joined_01056_01440 : List ℕ := joined_01056_01248 ++ joined_01248_01440
private theorem joined_01056_01440_eq :
    joined_01056_01440 = (List.range' 1056 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_01056_01248_eq joined_01248_01440_eq).trans
    (filtered_range_append 1056 192 192)

private def joined_00672_01440 : List ℕ := joined_00672_01056 ++ joined_01056_01440
private theorem joined_00672_01440_eq :
    joined_00672_01440 = (List.range' 672 768).filter smallPrimeTest :=
  (congrArg₂ List.append joined_00672_01056_eq joined_01056_01440_eq).trans
    (filtered_range_append 672 384 384)

private def joined_00000_01440 : List ℕ := joined_00000_00672 ++ joined_00672_01440
private theorem joined_00000_01440_eq :
    joined_00000_01440 = (List.range' 0 1440).filter smallPrimeTest :=
  (congrArg₂ List.append joined_00000_00672_eq joined_00672_01440_eq).trans
    (filtered_range_append 0 672 768)

private def joined_01536_01728 : List ℕ := block_01536_01632 ++ block_01632_01728
private theorem joined_01536_01728_eq :
    joined_01536_01728 = (List.range' 1536 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_01536_01632_eq block_01632_01728_eq).trans
    (filtered_range_append 1536 96 96)

private def joined_01440_01728 : List ℕ := block_01440_01536 ++ joined_01536_01728
private theorem joined_01440_01728_eq :
    joined_01440_01728 = (List.range' 1440 288).filter smallPrimeTest :=
  (congrArg₂ List.append block_01440_01536_eq joined_01536_01728_eq).trans
    (filtered_range_append 1440 96 192)

private def joined_01728_01920 : List ℕ := block_01728_01824 ++ block_01824_01920
private theorem joined_01728_01920_eq :
    joined_01728_01920 = (List.range' 1728 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_01728_01824_eq block_01824_01920_eq).trans
    (filtered_range_append 1728 96 96)

private def joined_01920_02112 : List ℕ := block_01920_02016 ++ block_02016_02112
private theorem joined_01920_02112_eq :
    joined_01920_02112 = (List.range' 1920 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_01920_02016_eq block_02016_02112_eq).trans
    (filtered_range_append 1920 96 96)

private def joined_01728_02112 : List ℕ := joined_01728_01920 ++ joined_01920_02112
private theorem joined_01728_02112_eq :
    joined_01728_02112 = (List.range' 1728 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_01728_01920_eq joined_01920_02112_eq).trans
    (filtered_range_append 1728 192 192)

private def joined_01440_02112 : List ℕ := joined_01440_01728 ++ joined_01728_02112
private theorem joined_01440_02112_eq :
    joined_01440_02112 = (List.range' 1440 672).filter smallPrimeTest :=
  (congrArg₂ List.append joined_01440_01728_eq joined_01728_02112_eq).trans
    (filtered_range_append 1440 288 384)

private def joined_02112_02304 : List ℕ := block_02112_02208 ++ block_02208_02304
private theorem joined_02112_02304_eq :
    joined_02112_02304 = (List.range' 2112 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_02112_02208_eq block_02208_02304_eq).trans
    (filtered_range_append 2112 96 96)

private def joined_02304_02496 : List ℕ := block_02304_02400 ++ block_02400_02496
private theorem joined_02304_02496_eq :
    joined_02304_02496 = (List.range' 2304 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_02304_02400_eq block_02400_02496_eq).trans
    (filtered_range_append 2304 96 96)

private def joined_02112_02496 : List ℕ := joined_02112_02304 ++ joined_02304_02496
private theorem joined_02112_02496_eq :
    joined_02112_02496 = (List.range' 2112 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_02112_02304_eq joined_02304_02496_eq).trans
    (filtered_range_append 2112 192 192)

private def joined_02496_02688 : List ℕ := block_02496_02592 ++ block_02592_02688
private theorem joined_02496_02688_eq :
    joined_02496_02688 = (List.range' 2496 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_02496_02592_eq block_02592_02688_eq).trans
    (filtered_range_append 2496 96 96)

private def joined_02688_02880 : List ℕ := block_02688_02784 ++ block_02784_02880
private theorem joined_02688_02880_eq :
    joined_02688_02880 = (List.range' 2688 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_02688_02784_eq block_02784_02880_eq).trans
    (filtered_range_append 2688 96 96)

private def joined_02496_02880 : List ℕ := joined_02496_02688 ++ joined_02688_02880
private theorem joined_02496_02880_eq :
    joined_02496_02880 = (List.range' 2496 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_02496_02688_eq joined_02688_02880_eq).trans
    (filtered_range_append 2496 192 192)

private def joined_02112_02880 : List ℕ := joined_02112_02496 ++ joined_02496_02880
private theorem joined_02112_02880_eq :
    joined_02112_02880 = (List.range' 2112 768).filter smallPrimeTest :=
  (congrArg₂ List.append joined_02112_02496_eq joined_02496_02880_eq).trans
    (filtered_range_append 2112 384 384)

private def joined_01440_02880 : List ℕ := joined_01440_02112 ++ joined_02112_02880
private theorem joined_01440_02880_eq :
    joined_01440_02880 = (List.range' 1440 1440).filter smallPrimeTest :=
  (congrArg₂ List.append joined_01440_02112_eq joined_02112_02880_eq).trans
    (filtered_range_append 1440 672 768)

private def joined_00000_02880 : List ℕ := joined_00000_01440 ++ joined_01440_02880
private theorem joined_00000_02880_eq :
    joined_00000_02880 = (List.range' 0 2880).filter smallPrimeTest :=
  (congrArg₂ List.append joined_00000_01440_eq joined_01440_02880_eq).trans
    (filtered_range_append 0 1440 1440)

private def joined_02976_03168 : List ℕ := block_02976_03072 ++ block_03072_03168
private theorem joined_02976_03168_eq :
    joined_02976_03168 = (List.range' 2976 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_02976_03072_eq block_03072_03168_eq).trans
    (filtered_range_append 2976 96 96)

private def joined_02880_03168 : List ℕ := block_02880_02976 ++ joined_02976_03168
private theorem joined_02880_03168_eq :
    joined_02880_03168 = (List.range' 2880 288).filter smallPrimeTest :=
  (congrArg₂ List.append block_02880_02976_eq joined_02976_03168_eq).trans
    (filtered_range_append 2880 96 192)

private def joined_03168_03360 : List ℕ := block_03168_03264 ++ block_03264_03360
private theorem joined_03168_03360_eq :
    joined_03168_03360 = (List.range' 3168 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_03168_03264_eq block_03264_03360_eq).trans
    (filtered_range_append 3168 96 96)

private def joined_03360_03552 : List ℕ := block_03360_03456 ++ block_03456_03552
private theorem joined_03360_03552_eq :
    joined_03360_03552 = (List.range' 3360 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_03360_03456_eq block_03456_03552_eq).trans
    (filtered_range_append 3360 96 96)

private def joined_03168_03552 : List ℕ := joined_03168_03360 ++ joined_03360_03552
private theorem joined_03168_03552_eq :
    joined_03168_03552 = (List.range' 3168 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_03168_03360_eq joined_03360_03552_eq).trans
    (filtered_range_append 3168 192 192)

private def joined_02880_03552 : List ℕ := joined_02880_03168 ++ joined_03168_03552
private theorem joined_02880_03552_eq :
    joined_02880_03552 = (List.range' 2880 672).filter smallPrimeTest :=
  (congrArg₂ List.append joined_02880_03168_eq joined_03168_03552_eq).trans
    (filtered_range_append 2880 288 384)

private def joined_03552_03744 : List ℕ := block_03552_03648 ++ block_03648_03744
private theorem joined_03552_03744_eq :
    joined_03552_03744 = (List.range' 3552 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_03552_03648_eq block_03648_03744_eq).trans
    (filtered_range_append 3552 96 96)

private def joined_03744_03936 : List ℕ := block_03744_03840 ++ block_03840_03936
private theorem joined_03744_03936_eq :
    joined_03744_03936 = (List.range' 3744 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_03744_03840_eq block_03840_03936_eq).trans
    (filtered_range_append 3744 96 96)

private def joined_03552_03936 : List ℕ := joined_03552_03744 ++ joined_03744_03936
private theorem joined_03552_03936_eq :
    joined_03552_03936 = (List.range' 3552 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_03552_03744_eq joined_03744_03936_eq).trans
    (filtered_range_append 3552 192 192)

private def joined_03936_04128 : List ℕ := block_03936_04032 ++ block_04032_04128
private theorem joined_03936_04128_eq :
    joined_03936_04128 = (List.range' 3936 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_03936_04032_eq block_04032_04128_eq).trans
    (filtered_range_append 3936 96 96)

private def joined_04128_04320 : List ℕ := block_04128_04224 ++ block_04224_04320
private theorem joined_04128_04320_eq :
    joined_04128_04320 = (List.range' 4128 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_04128_04224_eq block_04224_04320_eq).trans
    (filtered_range_append 4128 96 96)

private def joined_03936_04320 : List ℕ := joined_03936_04128 ++ joined_04128_04320
private theorem joined_03936_04320_eq :
    joined_03936_04320 = (List.range' 3936 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_03936_04128_eq joined_04128_04320_eq).trans
    (filtered_range_append 3936 192 192)

private def joined_03552_04320 : List ℕ := joined_03552_03936 ++ joined_03936_04320
private theorem joined_03552_04320_eq :
    joined_03552_04320 = (List.range' 3552 768).filter smallPrimeTest :=
  (congrArg₂ List.append joined_03552_03936_eq joined_03936_04320_eq).trans
    (filtered_range_append 3552 384 384)

private def joined_02880_04320 : List ℕ := joined_02880_03552 ++ joined_03552_04320
private theorem joined_02880_04320_eq :
    joined_02880_04320 = (List.range' 2880 1440).filter smallPrimeTest :=
  (congrArg₂ List.append joined_02880_03552_eq joined_03552_04320_eq).trans
    (filtered_range_append 2880 672 768)

private def joined_04416_04608 : List ℕ := block_04416_04512 ++ block_04512_04608
private theorem joined_04416_04608_eq :
    joined_04416_04608 = (List.range' 4416 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_04416_04512_eq block_04512_04608_eq).trans
    (filtered_range_append 4416 96 96)

private def joined_04320_04608 : List ℕ := block_04320_04416 ++ joined_04416_04608
private theorem joined_04320_04608_eq :
    joined_04320_04608 = (List.range' 4320 288).filter smallPrimeTest :=
  (congrArg₂ List.append block_04320_04416_eq joined_04416_04608_eq).trans
    (filtered_range_append 4320 96 192)

private def joined_04608_04800 : List ℕ := block_04608_04704 ++ block_04704_04800
private theorem joined_04608_04800_eq :
    joined_04608_04800 = (List.range' 4608 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_04608_04704_eq block_04704_04800_eq).trans
    (filtered_range_append 4608 96 96)

private def joined_04800_04992 : List ℕ := block_04800_04896 ++ block_04896_04992
private theorem joined_04800_04992_eq :
    joined_04800_04992 = (List.range' 4800 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_04800_04896_eq block_04896_04992_eq).trans
    (filtered_range_append 4800 96 96)

private def joined_04608_04992 : List ℕ := joined_04608_04800 ++ joined_04800_04992
private theorem joined_04608_04992_eq :
    joined_04608_04992 = (List.range' 4608 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_04608_04800_eq joined_04800_04992_eq).trans
    (filtered_range_append 4608 192 192)

private def joined_04320_04992 : List ℕ := joined_04320_04608 ++ joined_04608_04992
private theorem joined_04320_04992_eq :
    joined_04320_04992 = (List.range' 4320 672).filter smallPrimeTest :=
  (congrArg₂ List.append joined_04320_04608_eq joined_04608_04992_eq).trans
    (filtered_range_append 4320 288 384)

private def joined_04992_05184 : List ℕ := block_04992_05088 ++ block_05088_05184
private theorem joined_04992_05184_eq :
    joined_04992_05184 = (List.range' 4992 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_04992_05088_eq block_05088_05184_eq).trans
    (filtered_range_append 4992 96 96)

private def joined_05184_05376 : List ℕ := block_05184_05280 ++ block_05280_05376
private theorem joined_05184_05376_eq :
    joined_05184_05376 = (List.range' 5184 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_05184_05280_eq block_05280_05376_eq).trans
    (filtered_range_append 5184 96 96)

private def joined_04992_05376 : List ℕ := joined_04992_05184 ++ joined_05184_05376
private theorem joined_04992_05376_eq :
    joined_04992_05376 = (List.range' 4992 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_04992_05184_eq joined_05184_05376_eq).trans
    (filtered_range_append 4992 192 192)

private def joined_05376_05568 : List ℕ := block_05376_05472 ++ block_05472_05568
private theorem joined_05376_05568_eq :
    joined_05376_05568 = (List.range' 5376 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_05376_05472_eq block_05472_05568_eq).trans
    (filtered_range_append 5376 96 96)

private def joined_05568_05760 : List ℕ := block_05568_05664 ++ block_05664_05760
private theorem joined_05568_05760_eq :
    joined_05568_05760 = (List.range' 5568 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_05568_05664_eq block_05664_05760_eq).trans
    (filtered_range_append 5568 96 96)

private def joined_05376_05760 : List ℕ := joined_05376_05568 ++ joined_05568_05760
private theorem joined_05376_05760_eq :
    joined_05376_05760 = (List.range' 5376 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_05376_05568_eq joined_05568_05760_eq).trans
    (filtered_range_append 5376 192 192)

private def joined_04992_05760 : List ℕ := joined_04992_05376 ++ joined_05376_05760
private theorem joined_04992_05760_eq :
    joined_04992_05760 = (List.range' 4992 768).filter smallPrimeTest :=
  (congrArg₂ List.append joined_04992_05376_eq joined_05376_05760_eq).trans
    (filtered_range_append 4992 384 384)

private def joined_04320_05760 : List ℕ := joined_04320_04992 ++ joined_04992_05760
private theorem joined_04320_05760_eq :
    joined_04320_05760 = (List.range' 4320 1440).filter smallPrimeTest :=
  (congrArg₂ List.append joined_04320_04992_eq joined_04992_05760_eq).trans
    (filtered_range_append 4320 672 768)

private def joined_02880_05760 : List ℕ := joined_02880_04320 ++ joined_04320_05760
private theorem joined_02880_05760_eq :
    joined_02880_05760 = (List.range' 2880 2880).filter smallPrimeTest :=
  (congrArg₂ List.append joined_02880_04320_eq joined_04320_05760_eq).trans
    (filtered_range_append 2880 1440 1440)

private def joined_00000_05760 : List ℕ := joined_00000_02880 ++ joined_02880_05760
private theorem joined_00000_05760_eq :
    joined_00000_05760 = (List.range' 0 5760).filter smallPrimeTest :=
  (congrArg₂ List.append joined_00000_02880_eq joined_02880_05760_eq).trans
    (filtered_range_append 0 2880 2880)

private def joined_05856_06048 : List ℕ := block_05856_05952 ++ block_05952_06048
private theorem joined_05856_06048_eq :
    joined_05856_06048 = (List.range' 5856 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_05856_05952_eq block_05952_06048_eq).trans
    (filtered_range_append 5856 96 96)

private def joined_05760_06048 : List ℕ := block_05760_05856 ++ joined_05856_06048
private theorem joined_05760_06048_eq :
    joined_05760_06048 = (List.range' 5760 288).filter smallPrimeTest :=
  (congrArg₂ List.append block_05760_05856_eq joined_05856_06048_eq).trans
    (filtered_range_append 5760 96 192)

private def joined_06048_06240 : List ℕ := block_06048_06144 ++ block_06144_06240
private theorem joined_06048_06240_eq :
    joined_06048_06240 = (List.range' 6048 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_06048_06144_eq block_06144_06240_eq).trans
    (filtered_range_append 6048 96 96)

private def joined_06240_06432 : List ℕ := block_06240_06336 ++ block_06336_06432
private theorem joined_06240_06432_eq :
    joined_06240_06432 = (List.range' 6240 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_06240_06336_eq block_06336_06432_eq).trans
    (filtered_range_append 6240 96 96)

private def joined_06048_06432 : List ℕ := joined_06048_06240 ++ joined_06240_06432
private theorem joined_06048_06432_eq :
    joined_06048_06432 = (List.range' 6048 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_06048_06240_eq joined_06240_06432_eq).trans
    (filtered_range_append 6048 192 192)

private def joined_05760_06432 : List ℕ := joined_05760_06048 ++ joined_06048_06432
private theorem joined_05760_06432_eq :
    joined_05760_06432 = (List.range' 5760 672).filter smallPrimeTest :=
  (congrArg₂ List.append joined_05760_06048_eq joined_06048_06432_eq).trans
    (filtered_range_append 5760 288 384)

private def joined_06432_06624 : List ℕ := block_06432_06528 ++ block_06528_06624
private theorem joined_06432_06624_eq :
    joined_06432_06624 = (List.range' 6432 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_06432_06528_eq block_06528_06624_eq).trans
    (filtered_range_append 6432 96 96)

private def joined_06624_06816 : List ℕ := block_06624_06720 ++ block_06720_06816
private theorem joined_06624_06816_eq :
    joined_06624_06816 = (List.range' 6624 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_06624_06720_eq block_06720_06816_eq).trans
    (filtered_range_append 6624 96 96)

private def joined_06432_06816 : List ℕ := joined_06432_06624 ++ joined_06624_06816
private theorem joined_06432_06816_eq :
    joined_06432_06816 = (List.range' 6432 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_06432_06624_eq joined_06624_06816_eq).trans
    (filtered_range_append 6432 192 192)

private def joined_06816_07008 : List ℕ := block_06816_06912 ++ block_06912_07008
private theorem joined_06816_07008_eq :
    joined_06816_07008 = (List.range' 6816 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_06816_06912_eq block_06912_07008_eq).trans
    (filtered_range_append 6816 96 96)

private def joined_07008_07200 : List ℕ := block_07008_07104 ++ block_07104_07200
private theorem joined_07008_07200_eq :
    joined_07008_07200 = (List.range' 7008 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_07008_07104_eq block_07104_07200_eq).trans
    (filtered_range_append 7008 96 96)

private def joined_06816_07200 : List ℕ := joined_06816_07008 ++ joined_07008_07200
private theorem joined_06816_07200_eq :
    joined_06816_07200 = (List.range' 6816 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_06816_07008_eq joined_07008_07200_eq).trans
    (filtered_range_append 6816 192 192)

private def joined_06432_07200 : List ℕ := joined_06432_06816 ++ joined_06816_07200
private theorem joined_06432_07200_eq :
    joined_06432_07200 = (List.range' 6432 768).filter smallPrimeTest :=
  (congrArg₂ List.append joined_06432_06816_eq joined_06816_07200_eq).trans
    (filtered_range_append 6432 384 384)

private def joined_05760_07200 : List ℕ := joined_05760_06432 ++ joined_06432_07200
private theorem joined_05760_07200_eq :
    joined_05760_07200 = (List.range' 5760 1440).filter smallPrimeTest :=
  (congrArg₂ List.append joined_05760_06432_eq joined_06432_07200_eq).trans
    (filtered_range_append 5760 672 768)

private def joined_07296_07488 : List ℕ := block_07296_07392 ++ block_07392_07488
private theorem joined_07296_07488_eq :
    joined_07296_07488 = (List.range' 7296 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_07296_07392_eq block_07392_07488_eq).trans
    (filtered_range_append 7296 96 96)

private def joined_07200_07488 : List ℕ := block_07200_07296 ++ joined_07296_07488
private theorem joined_07200_07488_eq :
    joined_07200_07488 = (List.range' 7200 288).filter smallPrimeTest :=
  (congrArg₂ List.append block_07200_07296_eq joined_07296_07488_eq).trans
    (filtered_range_append 7200 96 192)

private def joined_07488_07680 : List ℕ := block_07488_07584 ++ block_07584_07680
private theorem joined_07488_07680_eq :
    joined_07488_07680 = (List.range' 7488 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_07488_07584_eq block_07584_07680_eq).trans
    (filtered_range_append 7488 96 96)

private def joined_07680_07872 : List ℕ := block_07680_07776 ++ block_07776_07872
private theorem joined_07680_07872_eq :
    joined_07680_07872 = (List.range' 7680 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_07680_07776_eq block_07776_07872_eq).trans
    (filtered_range_append 7680 96 96)

private def joined_07488_07872 : List ℕ := joined_07488_07680 ++ joined_07680_07872
private theorem joined_07488_07872_eq :
    joined_07488_07872 = (List.range' 7488 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_07488_07680_eq joined_07680_07872_eq).trans
    (filtered_range_append 7488 192 192)

private def joined_07200_07872 : List ℕ := joined_07200_07488 ++ joined_07488_07872
private theorem joined_07200_07872_eq :
    joined_07200_07872 = (List.range' 7200 672).filter smallPrimeTest :=
  (congrArg₂ List.append joined_07200_07488_eq joined_07488_07872_eq).trans
    (filtered_range_append 7200 288 384)

private def joined_07872_08064 : List ℕ := block_07872_07968 ++ block_07968_08064
private theorem joined_07872_08064_eq :
    joined_07872_08064 = (List.range' 7872 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_07872_07968_eq block_07968_08064_eq).trans
    (filtered_range_append 7872 96 96)

private def joined_08064_08256 : List ℕ := block_08064_08160 ++ block_08160_08256
private theorem joined_08064_08256_eq :
    joined_08064_08256 = (List.range' 8064 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_08064_08160_eq block_08160_08256_eq).trans
    (filtered_range_append 8064 96 96)

private def joined_07872_08256 : List ℕ := joined_07872_08064 ++ joined_08064_08256
private theorem joined_07872_08256_eq :
    joined_07872_08256 = (List.range' 7872 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_07872_08064_eq joined_08064_08256_eq).trans
    (filtered_range_append 7872 192 192)

private def joined_08256_08448 : List ℕ := block_08256_08352 ++ block_08352_08448
private theorem joined_08256_08448_eq :
    joined_08256_08448 = (List.range' 8256 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_08256_08352_eq block_08352_08448_eq).trans
    (filtered_range_append 8256 96 96)

private def joined_08448_08640 : List ℕ := block_08448_08544 ++ block_08544_08640
private theorem joined_08448_08640_eq :
    joined_08448_08640 = (List.range' 8448 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_08448_08544_eq block_08544_08640_eq).trans
    (filtered_range_append 8448 96 96)

private def joined_08256_08640 : List ℕ := joined_08256_08448 ++ joined_08448_08640
private theorem joined_08256_08640_eq :
    joined_08256_08640 = (List.range' 8256 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_08256_08448_eq joined_08448_08640_eq).trans
    (filtered_range_append 8256 192 192)

private def joined_07872_08640 : List ℕ := joined_07872_08256 ++ joined_08256_08640
private theorem joined_07872_08640_eq :
    joined_07872_08640 = (List.range' 7872 768).filter smallPrimeTest :=
  (congrArg₂ List.append joined_07872_08256_eq joined_08256_08640_eq).trans
    (filtered_range_append 7872 384 384)

private def joined_07200_08640 : List ℕ := joined_07200_07872 ++ joined_07872_08640
private theorem joined_07200_08640_eq :
    joined_07200_08640 = (List.range' 7200 1440).filter smallPrimeTest :=
  (congrArg₂ List.append joined_07200_07872_eq joined_07872_08640_eq).trans
    (filtered_range_append 7200 672 768)

private def joined_05760_08640 : List ℕ := joined_05760_07200 ++ joined_07200_08640
private theorem joined_05760_08640_eq :
    joined_05760_08640 = (List.range' 5760 2880).filter smallPrimeTest :=
  (congrArg₂ List.append joined_05760_07200_eq joined_07200_08640_eq).trans
    (filtered_range_append 5760 1440 1440)

private def joined_08736_08928 : List ℕ := block_08736_08832 ++ block_08832_08928
private theorem joined_08736_08928_eq :
    joined_08736_08928 = (List.range' 8736 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_08736_08832_eq block_08832_08928_eq).trans
    (filtered_range_append 8736 96 96)

private def joined_08640_08928 : List ℕ := block_08640_08736 ++ joined_08736_08928
private theorem joined_08640_08928_eq :
    joined_08640_08928 = (List.range' 8640 288).filter smallPrimeTest :=
  (congrArg₂ List.append block_08640_08736_eq joined_08736_08928_eq).trans
    (filtered_range_append 8640 96 192)

private def joined_08928_09120 : List ℕ := block_08928_09024 ++ block_09024_09120
private theorem joined_08928_09120_eq :
    joined_08928_09120 = (List.range' 8928 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_08928_09024_eq block_09024_09120_eq).trans
    (filtered_range_append 8928 96 96)

private def joined_09120_09312 : List ℕ := block_09120_09216 ++ block_09216_09312
private theorem joined_09120_09312_eq :
    joined_09120_09312 = (List.range' 9120 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_09120_09216_eq block_09216_09312_eq).trans
    (filtered_range_append 9120 96 96)

private def joined_08928_09312 : List ℕ := joined_08928_09120 ++ joined_09120_09312
private theorem joined_08928_09312_eq :
    joined_08928_09312 = (List.range' 8928 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_08928_09120_eq joined_09120_09312_eq).trans
    (filtered_range_append 8928 192 192)

private def joined_08640_09312 : List ℕ := joined_08640_08928 ++ joined_08928_09312
private theorem joined_08640_09312_eq :
    joined_08640_09312 = (List.range' 8640 672).filter smallPrimeTest :=
  (congrArg₂ List.append joined_08640_08928_eq joined_08928_09312_eq).trans
    (filtered_range_append 8640 288 384)

private def joined_09312_09504 : List ℕ := block_09312_09408 ++ block_09408_09504
private theorem joined_09312_09504_eq :
    joined_09312_09504 = (List.range' 9312 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_09312_09408_eq block_09408_09504_eq).trans
    (filtered_range_append 9312 96 96)

private def joined_09504_09696 : List ℕ := block_09504_09600 ++ block_09600_09696
private theorem joined_09504_09696_eq :
    joined_09504_09696 = (List.range' 9504 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_09504_09600_eq block_09600_09696_eq).trans
    (filtered_range_append 9504 96 96)

private def joined_09312_09696 : List ℕ := joined_09312_09504 ++ joined_09504_09696
private theorem joined_09312_09696_eq :
    joined_09312_09696 = (List.range' 9312 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_09312_09504_eq joined_09504_09696_eq).trans
    (filtered_range_append 9312 192 192)

private def joined_09696_09888 : List ℕ := block_09696_09792 ++ block_09792_09888
private theorem joined_09696_09888_eq :
    joined_09696_09888 = (List.range' 9696 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_09696_09792_eq block_09792_09888_eq).trans
    (filtered_range_append 9696 96 96)

private def joined_09888_10080 : List ℕ := block_09888_09984 ++ block_09984_10080
private theorem joined_09888_10080_eq :
    joined_09888_10080 = (List.range' 9888 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_09888_09984_eq block_09984_10080_eq).trans
    (filtered_range_append 9888 96 96)

private def joined_09696_10080 : List ℕ := joined_09696_09888 ++ joined_09888_10080
private theorem joined_09696_10080_eq :
    joined_09696_10080 = (List.range' 9696 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_09696_09888_eq joined_09888_10080_eq).trans
    (filtered_range_append 9696 192 192)

private def joined_09312_10080 : List ℕ := joined_09312_09696 ++ joined_09696_10080
private theorem joined_09312_10080_eq :
    joined_09312_10080 = (List.range' 9312 768).filter smallPrimeTest :=
  (congrArg₂ List.append joined_09312_09696_eq joined_09696_10080_eq).trans
    (filtered_range_append 9312 384 384)

private def joined_08640_10080 : List ℕ := joined_08640_09312 ++ joined_09312_10080
private theorem joined_08640_10080_eq :
    joined_08640_10080 = (List.range' 8640 1440).filter smallPrimeTest :=
  (congrArg₂ List.append joined_08640_09312_eq joined_09312_10080_eq).trans
    (filtered_range_append 8640 672 768)

private def joined_10176_10368 : List ℕ := block_10176_10272 ++ block_10272_10368
private theorem joined_10176_10368_eq :
    joined_10176_10368 = (List.range' 10176 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_10176_10272_eq block_10272_10368_eq).trans
    (filtered_range_append 10176 96 96)

private def joined_10080_10368 : List ℕ := block_10080_10176 ++ joined_10176_10368
private theorem joined_10080_10368_eq :
    joined_10080_10368 = (List.range' 10080 288).filter smallPrimeTest :=
  (congrArg₂ List.append block_10080_10176_eq joined_10176_10368_eq).trans
    (filtered_range_append 10080 96 192)

private def joined_10368_10560 : List ℕ := block_10368_10464 ++ block_10464_10560
private theorem joined_10368_10560_eq :
    joined_10368_10560 = (List.range' 10368 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_10368_10464_eq block_10464_10560_eq).trans
    (filtered_range_append 10368 96 96)

private def joined_10560_10752 : List ℕ := block_10560_10656 ++ block_10656_10752
private theorem joined_10560_10752_eq :
    joined_10560_10752 = (List.range' 10560 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_10560_10656_eq block_10656_10752_eq).trans
    (filtered_range_append 10560 96 96)

private def joined_10368_10752 : List ℕ := joined_10368_10560 ++ joined_10560_10752
private theorem joined_10368_10752_eq :
    joined_10368_10752 = (List.range' 10368 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_10368_10560_eq joined_10560_10752_eq).trans
    (filtered_range_append 10368 192 192)

private def joined_10080_10752 : List ℕ := joined_10080_10368 ++ joined_10368_10752
private theorem joined_10080_10752_eq :
    joined_10080_10752 = (List.range' 10080 672).filter smallPrimeTest :=
  (congrArg₂ List.append joined_10080_10368_eq joined_10368_10752_eq).trans
    (filtered_range_append 10080 288 384)

private def joined_10752_10944 : List ℕ := block_10752_10848 ++ block_10848_10944
private theorem joined_10752_10944_eq :
    joined_10752_10944 = (List.range' 10752 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_10752_10848_eq block_10848_10944_eq).trans
    (filtered_range_append 10752 96 96)

private def joined_10944_11136 : List ℕ := block_10944_11040 ++ block_11040_11136
private theorem joined_10944_11136_eq :
    joined_10944_11136 = (List.range' 10944 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_10944_11040_eq block_11040_11136_eq).trans
    (filtered_range_append 10944 96 96)

private def joined_10752_11136 : List ℕ := joined_10752_10944 ++ joined_10944_11136
private theorem joined_10752_11136_eq :
    joined_10752_11136 = (List.range' 10752 384).filter smallPrimeTest :=
  (congrArg₂ List.append joined_10752_10944_eq joined_10944_11136_eq).trans
    (filtered_range_append 10752 192 192)

private def joined_11136_11328 : List ℕ := block_11136_11232 ++ block_11232_11328
private theorem joined_11136_11328_eq :
    joined_11136_11328 = (List.range' 11136 192).filter smallPrimeTest :=
  (congrArg₂ List.append block_11136_11232_eq block_11232_11328_eq).trans
    (filtered_range_append 11136 96 96)

private def joined_11328_11471 : List ℕ := block_11328_11424 ++ block_11424_11471
private theorem joined_11328_11471_eq :
    joined_11328_11471 = (List.range' 11328 143).filter smallPrimeTest :=
  (congrArg₂ List.append block_11328_11424_eq block_11424_11471_eq).trans
    (filtered_range_append 11328 96 47)

private def joined_11136_11471 : List ℕ := joined_11136_11328 ++ joined_11328_11471
private theorem joined_11136_11471_eq :
    joined_11136_11471 = (List.range' 11136 335).filter smallPrimeTest :=
  (congrArg₂ List.append joined_11136_11328_eq joined_11328_11471_eq).trans
    (filtered_range_append 11136 192 143)

private def joined_10752_11471 : List ℕ := joined_10752_11136 ++ joined_11136_11471
private theorem joined_10752_11471_eq :
    joined_10752_11471 = (List.range' 10752 719).filter smallPrimeTest :=
  (congrArg₂ List.append joined_10752_11136_eq joined_11136_11471_eq).trans
    (filtered_range_append 10752 384 335)

private def joined_10080_11471 : List ℕ := joined_10080_10752 ++ joined_10752_11471
private theorem joined_10080_11471_eq :
    joined_10080_11471 = (List.range' 10080 1391).filter smallPrimeTest :=
  (congrArg₂ List.append joined_10080_10752_eq joined_10752_11471_eq).trans
    (filtered_range_append 10080 672 719)

private def joined_08640_11471 : List ℕ := joined_08640_10080 ++ joined_10080_11471
private theorem joined_08640_11471_eq :
    joined_08640_11471 = (List.range' 8640 2831).filter smallPrimeTest :=
  (congrArg₂ List.append joined_08640_10080_eq joined_10080_11471_eq).trans
    (filtered_range_append 8640 1440 1391)

private def joined_05760_11471 : List ℕ := joined_05760_08640 ++ joined_08640_11471
private theorem joined_05760_11471_eq :
    joined_05760_11471 = (List.range' 5760 5711).filter smallPrimeTest :=
  (congrArg₂ List.append joined_05760_08640_eq joined_08640_11471_eq).trans
    (filtered_range_append 5760 2880 2831)

private def joined_00000_11471 : List ℕ := joined_00000_05760 ++ joined_05760_11471
private theorem joined_00000_11471_eq :
    joined_00000_11471 = (List.range' 0 11471).filter smallPrimeTest :=
  (congrArg₂ List.append joined_00000_05760_eq joined_05760_11471_eq).trans
    (filtered_range_append 0 5760 5711)

def certifiedPrimes : List ℕ := joined_00000_11471

theorem certified_primes_eq : certifiedPrimes = primeList 11471 := by
  calc
    certifiedPrimes = (List.range' 0 11471).filter smallPrimeTest := joined_00000_11471_eq
    _ = (List.range 11471).filter smallPrimeTest :=
      congrArg (List.filter smallPrimeTest) (List.range_eq_range' (n := 11471)).symm
    _ = primeList 11471 := by
      unfold primeList
      apply List.filter_congr
      intro n hn
      exact (decide_prime_eq_smallPrimeTest n (List.mem_range.mp hn)).symm

end PrimePrefixZero

namespace PrimePrefixZero

private def matchingPrefixesAux : ℕ → List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | _ + 1, _ :: _, [] => []
  | fuel + 1, x :: xs, y :: ys =>
      if x.2 < y then
        matchingPrefixesAux fuel xs (y :: ys)
      else if y < x.2 then
        matchingPrefixesAux fuel (x :: xs) ys
      else
        x :: matchingPrefixesAux fuel xs (y :: ys)

/-- Merge two lists ordered by their prefix sums, keeping the matching pairs from the first list. -/
def matchingPrefixes (xs : List (ℕ × ℕ)) (ys : List ℕ) : List (ℕ × ℕ) :=
  matchingPrefixesAux (xs.length + ys.length) xs ys

private theorem mem_matchingPrefixesAux (p : ℕ × ℕ) (fuel : ℕ)
    (xs : List (ℕ × ℕ)) (ys : List ℕ) (hsize : xs.length + ys.length ≤ fuel)
    (hx : xs.Pairwise (fun a b => a.2 ≤ b.2)) (hy : ys.Pairwise (· ≤ ·)) :
    p ∈ matchingPrefixesAux fuel xs ys ↔ p ∈ xs ∧ p.2 ∈ ys := by
  induction fuel generalizing xs ys with
  | zero =>
    have hxlen : xs.length = 0 := by omega
    have hxnil : xs = [] := List.length_eq_zero_iff.mp hxlen
    simp [matchingPrefixesAux, hxnil]
  | succ fuel ih =>
    cases xs with
    | nil => simp [matchingPrefixesAux]
    | cons x xs =>
      cases ys with
      | nil => simp [matchingPrefixesAux]
      | cons y ys =>
        obtain ⟨hxhead, hxtail⟩ := List.pairwise_cons.mp hx
        obtain ⟨hyhead, hytail⟩ := List.pairwise_cons.mp hy
        have hdropx : xs.length + (y :: ys).length ≤ fuel := by
          simp only [List.length_cons] at hsize ⊢
          omega
        have hdropy : (x :: xs).length + ys.length ≤ fuel := by
          simp only [List.length_cons] at hsize ⊢
          omega
        by_cases hxy : x.2 < y
        · rw [matchingPrefixesAux, if_pos hxy, ih xs (y :: ys) hdropx hxtail hy]
          have hxnot : x.2 ∉ y :: ys := by
            intro hmem
            rcases List.mem_cons.mp hmem with heq | hmem
            · omega
            · exact (not_le_of_gt hxy) (hyhead _ hmem)
          constructor
          · rintro ⟨hpx, hpy⟩
            exact ⟨List.mem_cons_of_mem _ hpx, hpy⟩
          · rintro ⟨hpx, hpy⟩
            rcases List.mem_cons.mp hpx with heq | hpx
            · subst p
              exact (hxnot hpy).elim
            · exact ⟨hpx, hpy⟩
        · by_cases hyx : y < x.2
          · rw [matchingPrefixesAux, if_neg hxy, if_pos hyx, ih (x :: xs) ys hdropy hx hytail]
            constructor
            · rintro ⟨hpx, hpy⟩
              exact ⟨hpx, List.mem_cons_of_mem _ hpy⟩
            · rintro ⟨hpx, hpy⟩
              refine ⟨hpx, ?_⟩
              rcases List.mem_cons.mp hpy with heq | hpy
              · have hle : x.2 ≤ p.2 := by
                  rcases List.mem_cons.mp hpx with h | h
                  · simp [h]
                  · exact hxhead _ h
                omega
              · exact hpy
          · have heq : x.2 = y := by omega
            rw [matchingPrefixesAux, if_neg hxy, if_neg hyx, List.mem_cons,
              ih xs (y :: ys) hdropx hxtail hy]
            constructor
            · rintro (h | ⟨hpx, hpy⟩)
              · subst p
                exact ⟨List.mem_cons_self, List.mem_cons.mpr (Or.inl heq)⟩
              · exact ⟨List.mem_cons_of_mem _ hpx, hpy⟩
            · rintro ⟨hpx, hpy⟩
              rcases List.mem_cons.mp hpx with h | hpx
              · exact Or.inl h
              · exact Or.inr ⟨hpx, hpy⟩

theorem mem_matchingPrefixes {p : ℕ × ℕ} {xs : List (ℕ × ℕ)} {ys : List ℕ}
    (hx : xs.Pairwise (fun a b => a.2 ≤ b.2)) (hy : ys.Pairwise (· ≤ ·)) :
    p ∈ matchingPrefixes xs ys ↔ p ∈ xs ∧ p.2 ∈ ys :=
  mem_matchingPrefixesAux p _ xs ys (le_refl _) hx hy

end PrimePrefixZero

namespace PrimePrefixZero

open OMA.S_oeis_a309655

private def prefixValues : List ℕ := (prefixFromList certifiedPrimes).toList

set_option maxRecDepth 50000 in
private theorem prime_list_length : certifiedPrimes.length = 1382 := by
  decide +kernel

private theorem prefix_data_eq : prefixFromList certifiedPrimes = prefixValues.toArray := by
  simp [prefixValues]

private theorem prefix_values_length : prefixValues.length = 1383 := by
  simp [prefixValues, prefixFromList, prefixSums_length, prime_list_length]

private theorem prefix_at (i : ℕ) (hi : i < prefixValues.length) : prefixValues[i] = S i := by
  have hlen : i ≤ certifiedPrimes.length := by
    rw [prefix_values_length] at hi
    rw [prime_list_length]
    omega
  have he := sum_eq_prefixFromList 11471 i certifiedPrimes certified_primes_eq hlen
  rw [prefix_data_eq] at he
  have har : i < prefixValues.toArray.size := by simpa using hi
  rw [getElem!_pos prefixValues.toArray i har, List.getElem_toArray] at he
  exact he.symm

private def doubledData : List (ℕ × ℕ) :=
  ((prefixValues.take 1001).zipIdx).map fun (s, i) => (i, 2 * s)

private theorem doubled_data_length : doubledData.length = 1001 := by
  simp [doubledData, prefix_values_length]

private theorem doubled_at (i : ℕ) (hi : i < doubledData.length) :
    doubledData[i] = (i, 2 * S i) := by
  have hb : i < prefixValues.length := by
    rw [doubled_data_length] at hi
    rw [prefix_values_length]
    omega
  simp [doubledData, List.getElem_zipIdx, List.getElem_take, prefix_at i hb]

private theorem doubled_sorted : doubledData.Pairwise (fun a b => a.2 ≤ b.2) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [doubled_at i hi, doubled_at j hj]
  exact Nat.mul_le_mul_left 2 (strictMono_prefix_sum.monotone hij.le)

private theorem prefix_sorted : prefixValues.Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [prefix_at i hi, prefix_at j hj]
  exact strictMono_prefix_sum.monotone hij.le

private theorem doubled_mem (n v : ℕ) :
    (n, v) ∈ doubledData ↔ n ≤ 1000 ∧ v = 2 * S n := by
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
    rw [doubled_at i hi] at he
    rw [doubled_data_length] at hi
    have hi' : i = n := congrArg Prod.fst he
    subst i
    exact ⟨by omega, (congrArg Prod.snd he).symm⟩
  · rintro ⟨hn, rfl⟩
    have hi : n < doubledData.length := by rw [doubled_data_length]; omega
    exact List.mem_iff_getElem.mpr ⟨n, hi, doubled_at n hi⟩

set_option maxRecDepth 50000 in
private theorem double_prefix_limit : 2 * S 1000 ≤ S 1382 := by
  rw [← prefix_at 1000 (by rw [prefix_values_length]; decide),
      ← prefix_at 1382 (by rw [prefix_values_length]; decide)]
  decide +kernel

private theorem matching_characterization (n : ℕ) (hn : n ≤ 1000) :
    n ∈ (matchingPrefixes doubledData prefixValues).map Prod.fst ↔ a n = 0 := by
  rw [List.mem_map, zero_iff_double_prefix]
  constructor
  · rintro ⟨⟨i, v⟩, h, hi⟩
    change i = n at hi
    subst i
    have h' := (mem_matchingPrefixes doubled_sorted prefix_sorted).mp h
    have hv := (doubled_mem n v).mp h'.1
    obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp h'.2
    rw [prefix_at k hk, hv.2] at he
    refine ⟨k, ?_, he⟩
    by_contra! hlt
    have hlt' := strictMono_prefix_sum hlt
    omega
  · rintro ⟨k, _, hk⟩
    have hle := (Nat.mul_le_mul_left 2 (strictMono_prefix_sum.monotone hn)).trans double_prefix_limit
    have hk' : k ≤ 1382 := by
      apply strictMono_prefix_sum.le_iff_le.mp
      rw [hk]
      exact hle
    have hidx : k < prefixValues.length := by rw [prefix_values_length]; omega
    have hmem : 2 * S n ∈ prefixValues :=
      List.mem_iff_getElem.mpr ⟨k, hidx, (prefix_at k hidx).trans hk⟩
    exact ⟨(n, 2 * S n), (mem_matchingPrefixes doubled_sorted prefix_sorted).mpr
      ⟨(doubled_mem n _).mpr ⟨hn, rfl⟩, hmem⟩, rfl⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_zero_indices :
    (matchingPrefixes doubledData prefixValues).map Prod.fst = [0, 2, 532] := by
  decide +kernel

end PrimePrefixZero

theorem OMA.solution : OMA.R_oeis_a309655_R1.H1 := by
  intro n hn
  have hc := (PrimePrefixZero.matching_characterization n hn).symm
  rw [PrimePrefixZero.checked_zero_indices] at hc
  simpa using hc
