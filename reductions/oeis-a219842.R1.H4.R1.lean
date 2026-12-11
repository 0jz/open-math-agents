import OMAReductions.R_oeis_a219842_R1
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.AlmostPrime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.ReduceModChar

-- Credit: @mattdax
/-!
# Three certified families above 100 million

Let `u` be 1037 times the product of the primes through 79, and let `M = u²`.
The two primes `18M ± 1` work for every input `n = 3(a + b)` with `ab = M`.
Since `1037 = 17 · 61`, two prime exponents of M are four and the other twenty
are two. Thus M has `5² · 3²⁰` divisors. Exchanging complementary divisors is
the only duplication. The central pair `(u, u)` occurs once.

Lucas order certificates below establish both primalities by repeated squaring.
The cardinality proof counts the image of the divisor set without enumerating
its elements. For `n = 3k`, membership is equivalent to `t² + 4M = k²` for
some natural number `t`. The second hypothesis is restricted to the remaining
multiples of three. For the other residue classes a modular decoding argument
counts disjoint inputs from twelve further twin pairs. Two hundred additional
splits, with both primes certified by the same Lucas criterion, cover every
nonmultiple of three in the first interval of length 300.

The growing sieve uses a primorial for the smallest primes and counts the
forbidden residues of larger primes in dyadic intervals. For each input above
100 million it gives eight splits where both candidates survive to a cutoff of
order (log n)^(9/8). A short-summand version gives upper and lower bounds on the least prime factor
of either candidate if it is composite.

The power sieve below strengthens this to a uniform polynomial cutoff.
For every n > 357 there are at least fifteen choices of a with 0 < 3a < n
such that every prime divisor p of either 6a(n−3a) ± 1 satisfies p^48 > n.
In particular each number has at most 95 prime factors with multiplicity.
This is a simultaneous almost-prime result. The exact twin-prime conditions
in both remaining hypotheses are unchanged.
-/
namespace OMA.R_oeis_a219842_R1_H4_R1

private theorem factor_in_list {q : ℕ} (hq : q.Prime) (fs : List (ℕ × ℕ))
    (hd : q ∣ (fs.map (fun f => f.1 ^ f.2)).prod) : ∃ f ∈ fs, q ∣ f.1 := by
  induction fs with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact ⟨f, List.mem_cons_self, hq.dvd_of_dvd_pow h⟩
    · obtain ⟨z, hz, hzq⟩ := ih h
      exact ⟨z, List.mem_cons_of_mem _ hz, hzq⟩

/-- Lucas's order criterion, with the factorization of `p - 1` supplied as prime powers. -/
private theorem prime_by_order (p g : ℕ) (fs : List (ℕ × ℕ))
    (hf : p - 1 = (fs.map (fun f => f.1 ^ f.2)).prod)
    (hpow : (g : ZMod p) ^ (p - 1) = 1)
    (tests : ∀ f ∈ fs, f.1.Prime ∧ (g : ZMod p) ^ ((p - 1) / f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p g hpow
  intro q hq hd
  obtain ⟨f, hmem, hdiv⟩ := factor_in_list hq fs (hf ▸ hd)
  obtain ⟨hp, ht⟩ := tests f hmem
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv ▸ ht

private theorem prime_46567 : Nat.Prime 46567 := by
  apply prime_by_order _ 3 [(2, 1), (3, 2), (13, 1), (199, 1)] (by decide)
  · change (3 : ZMod 46567) ^ 46566 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_103841 : Nat.Prime 103841 := by
  apply prime_by_order _ 3 [(2, 5), (5, 1), (11, 1), (59, 1)] (by decide)
  · change (3 : ZMod 103841) ^ 103840 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_739493 : Nat.Prime 739493 := by
  apply prime_by_order _ 2 [(2, 2), (13, 1), (14221, 1)] (by decide)
  · change (2 : ZMod 739493) ^ 739492 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> constructor
    all_goals first
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_1478987 : Nat.Prime 1478987 := by
  apply prime_by_order _ 2 [(2, 1), (739493, 1)] (by decide)
  · change (2 : ZMod 1478987) ^ 1478986 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> constructor
    all_goals first
      | exact prime_739493
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_1676413 : Nat.Prime 1676413 := by
  apply prime_by_order _ 2 [(2, 2), (3, 2), (46567, 1)] (by decide)
  · change (2 : ZMod 1676413) ^ 1676412 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> constructor
    all_goals first
      | exact prime_46567
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_400157759 : Nat.Prime 400157759 := by
  apply prime_by_order _ 17 [(2, 1), (7, 1), (11, 1), (13, 1), (101, 1), (1979, 1)] (by decide)
  · change (17 : ZMod 400157759) ^ 400157758 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_1238016811 : Nat.Prime 1238016811 := by
  apply prime_by_order _ 2 [(2, 1), (3, 1), (5, 1), (131, 1), (199, 1), (1583, 1)] (by decide)
  · change (2 : ZMod 1238016811) ^ 1238016810 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_2644830271 : Nat.Prime 2644830271 := by
  apply prime_by_order _ 3 [(2, 1), (3, 2), (5, 1), (283, 1), (103841, 1)] (by decide)
  · change (3 : ZMod 2644830271) ^ 2644830270 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | exact prime_103841
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_443515176107 : Nat.Prime 443515176107 := by
  apply prime_by_order _ 2 [(2, 1), (179, 1), (739, 1), (1676413, 1)] (by decide)
  · change (2 : ZMod 443515176107) ^ 443515176106 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | exact prime_1676413
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_6209212465499 : Nat.Prime 6209212465499 := by
  apply prime_by_order _ 6 [(2, 1), (7, 1), (443515176107, 1)] (by decide)
  · change (6 : ZMod 6209212465499) ^ 6209212465498 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> constructor
    all_goals first
      | exact prime_443515176107
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_682241352138637 : Nat.Prime 682241352138637 := by
  apply prime_by_order _ 2 [(2, 2), (3, 1), (19, 1), (2417, 1), (1238016811, 1)] (by decide)
  · change (2 : ZMod 682241352138637) ^ 682241352138636 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | exact prime_1238016811
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_2847675403826670839 : Nat.Prime 2847675403826670839 := by
  apply prime_by_order _ 7 [(2, 1), (2087, 1), (682241352138637, 1)] (by decide)
  · change (7 : ZMod 2847675403826670839) ^ 2847675403826670838 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> constructor
    all_goals first
      | exact prime_682241352138637
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_39867455653573391747 : Nat.Prime 39867455653573391747 := by
  apply prime_by_order _ 2 [(2, 1), (7, 1), (2847675403826670839, 1)] (by decide)
  · change (2 : ZMod 39867455653573391747) ^ 39867455653573391746 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> constructor
    all_goals first
      | exact prime_2847675403826670839
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem prime_3784777035016336372109699 : Nat.Prime 3784777035016336372109699 := by
  apply prime_by_order _ 2 [(2, 1), (7, 1), (6781, 1), (39867455653573391747, 1)] (by decide)
  · change (2 : ZMod 3784777035016336372109699) ^ 3784777035016336372109698 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | exact prime_39867455653573391747
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem lower_prime : Nat.Prime 200403918579971328398163416232285793948618145079980910741959192929799 := by
  apply prime_by_order _ 83 [(2, 1), (401, 1), (6793, 1), (1478987, 1), (400157759, 1), (2644830271, 1), (6209212465499, 1), (3784777035016336372109699, 1)] (by decide)
  · change (83 : ZMod 200403918579971328398163416232285793948618145079980910741959192929799) ^ 200403918579971328398163416232285793948618145079980910741959192929798 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | exact prime_1478987
      | exact prime_400157759
      | exact prime_2644830271
      | exact prime_6209212465499
      | exact prime_3784777035016336372109699
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

private theorem upper_prime : Nat.Prime 200403918579971328398163416232285793948618145079980910741959192929801 := by
  apply prime_by_order _ 197 [(2, 3), (3, 4), (5, 2), (7, 2), (11, 2), (13, 2), (17, 4), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2), (47, 2), (53, 2), (59, 2), (61, 4), (67, 2), (71, 2), (73, 2), (79, 2)] (by decide)
  · change (197 : ZMod 200403918579971328398163416232285793948618145079980910741959192929801) ^ 200403918579971328398163416232285793948618145079980910741959192929800 = 1
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor
    all_goals first
      | (apply Nat.prime_def_minFac.mpr; decide +kernel)
      | (simp only [Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]; reduce_mod_char; decide)

/-- A sum and a product determine a pair of natural numbers up to exchange. -/
private theorem root_choices {a b u v : ℕ} (hs : a + b = u + v) (hp : a * b = u * v) :
    a = u ∨ a = v := by
  zify at hs hp ⊢
  have h : ((a : ℤ) - u) * (a - v) = 0 := by linear_combination (a : ℤ) * hs - hp
  rcases mul_eq_zero.mp h with h | h <;> omega

/-- At most two divisors produce any one input; complementary divisors produce the same input. -/
private theorem count_sums (m : ℕ) :
    m.divisors.card ≤ 2 * (m.divisors.image (fun d => 3 * (d + m / d))).card := by
  apply Finset.card_le_mul_card_image
  intro n hn
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
  apply le_trans (Finset.card_le_card (t := {u, m / u}) ?_) Finset.card_le_two
  intro a ha
  obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
  have hp (d : ℕ) (hd : d ∈ m.divisors) : d * (m / d) = m :=
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have h := root_choices (show a + m / a = u + m / u by omega) ((hp a ha).trans (hp u hu).symm)
  simpa only [Finset.mem_insert, Finset.mem_singleton] using h

/-- A square difference yields a positive factor pair with the prescribed sum. -/
private theorem split_of_discriminant {m k t : ℕ} (hm : 0 < m) (h : t ^ 2 + 4 * m = k ^ 2) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a + b ∧ a * b = m := by
  have ht : t < k := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    omega
  have modsq (x : ℕ) : x ^ 2 % 2 = x % 2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h]
  have same : t % 2 = k % 2 := by
    have eq := congrArg (fun j : ℕ => j % 2) h
    change (t ^ 2 + 4 * m) % 2 = k ^ 2 % 2 at eq
    rw [Nat.add_mod, Nat.mul_mod 4 m 2, modsq, modsq] at eq
    simpa using eq
  let a := k / 2 - t / 2
  have hk : k = 2 * a + t := by dsimp [a]; omega
  have hab : a * (a + t) = m := by rw [hk] at h; nlinarith only [h]
  exact ⟨a, a + t, by omega, by omega, by omega, hab⟩

/-- Membership in the image of the divisor-sum map is exactly a square test,
including the inputs with `k² < 4m`, where a natural subtraction would truncate. -/
theorem member_iff_discriminant {m k : ℕ} (hm : 0 < m) :
    3 * k ∈ m.divisors.image (fun d => 3 * (d + m / d)) ↔
      ∃ t : ℕ, t ^ 2 + 4 * m = k ^ 2 := by
  constructor
  · intro hn
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hn
    let b := m / a
    have hp : a * b = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
    have hk : k = a + b := by dsimp [b]; omega
    rw [← hp, hk]
    rcases le_total a b with h | h
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
      exact ⟨t, by rw [ht]; ring⟩
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
      exact ⟨t, by rw [ht]; ring⟩
  · rintro ⟨t, ht⟩
    obtain ⟨a, b, ha, _, hk, hp⟩ := split_of_discriminant hm ht
    apply Finset.mem_image.mpr
    refine ⟨a, Nat.mem_divisors.mpr ⟨⟨b, hp.symm⟩, hm.ne'⟩, ?_⟩
    rw [← hp, Nat.mul_div_cancel_left _ ha, hk]

private theorem divisors_prime_power {p : ℕ} (h : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card = e + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow h]

/-- Except at the square root, both complementary divisors occur in each fiber. -/
private theorem count_sums_upper {m u : ℕ} (hm : m = u * u) (hpos : 0 < m) :
    2 * ((m.divisors.image (fun d => 3 * (d + m / d))).card - 1) ≤ m.divisors.card := by
  let f := fun d => 3 * (d + m / d)
  let s := m.divisors.image f
  let fiber := fun n => m.divisors.filter (fun d => f d = n)
  have htwo (n : ℕ) (hn : n ∈ s.erase (6 * u)) : 2 ≤ (fiber n).card := by
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hn
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hs
    let e := m / d
    have hde : d * e = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hep : 0 < e := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hde.trans_ne hpos.ne'))
    have hed : e ∈ m.divisors := Nat.mem_divisors.mpr ⟨⟨d, by rwa [mul_comm, eq_comm]⟩, hpos.ne'⟩
    have hediv : m / e = d := by rw [← hde, Nat.mul_div_cancel _ hep]
    have hswap : f e = n := by dsimp [f] at heq ⊢; rw [hediv]; dsimp [e]; omega
    have hdiff : d ≠ e := by
      intro h
      have hu : d * d = u * u := by simpa only [← h] using hde.trans hm
      have hdu : d = u := Nat.mul_self_inj.mp hu
      apply hne
      change 3 * (d + e) = n at heq
      omega
    have hsub : ({d, e} : Finset ℕ) ⊆ fiber n := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hd, heq⟩
      · exact Finset.mem_filter.mpr ⟨hed, hswap⟩
    exact (Finset.card_pair hdiff).symm.trans_le (Finset.card_le_card hsub)
  change 2 * (s.card - 1) ≤ _
  calc
    _ ≤ 2 * (s.erase (6 * u)).card := Nat.mul_le_mul_left _ Finset.pred_card_le_card_erase
    _ = ∑ _i ∈ s.erase (6 * u), 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ s.erase (6 * u), (fiber i).card := Finset.sum_le_sum htwo
    _ ≤ ∑ i ∈ s, (fiber i).card := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by simp)
    _ = _ := (Finset.card_eq_sum_card_image f m.divisors).symm

private theorem count_factors (fs : List (ℕ × ℕ))
    (hp : ∀ f ∈ fs, f.1.Prime)
    (hc : (fs.map (fun f : ℕ × ℕ => f.1 ^ f.2)).Pairwise Nat.Coprime) :
    ((fs.map (fun f : ℕ × ℕ => f.1 ^ f.2)).prod).divisors.card = (fs.map (fun f : ℕ × ℕ => f.2 + 1)).prod := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hc
    simp only [List.map_cons, List.prod_cons]
    rw [(Nat.coprime_list_prod_right_iff.mpr hhead).card_divisors_mul,
      divisors_prime_power (hp f List.mem_cons_self), ih (fun g hg => hp g (List.mem_cons_of_mem _ hg)) htail]

private theorem divisor_count : (11133551032220629355453523124015877441589896948887828374553288496100 : ℕ).divisors.card = 87169610025 := by
  let fs : List (ℕ × ℕ) := [(2, 2), (3, 2), (5, 2), (7, 2), (11, 2), (13, 2), (17, 4), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2), (47, 2), (53, 2), (59, 2), (61, 4), (67, 2), (71, 2), (73, 2), (79, 2)]
  have heq : 11133551032220629355453523124015877441589896948887828374553288496100 = (fs.map (fun f : ℕ × ℕ => f.1 ^ f.2)).prod := by decide
  rw [heq, count_factors fs _ (by decide)]
  · decide
  · intro f hf
    have h : fs.all (fun g => decide g.1.Prime) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h f hf)

/-- Every factor pair of the certified product supplies an actual tail witness. -/
private theorem from_product {a b : ℕ} (hm : a * b = 11133551032220629355453523124015877441589896948887828374553288496100) :
    100000000 < 3 * (a + b) ∧ (18 * a * b + 1).Prime ∧ (18 * a * b - 1).Prime := by
  rw [Nat.mul_assoc, hm]
  refine ⟨?_, upper_prime, lower_prime⟩
  by_contra! h
  have lim := Nat.mul_le_mul (show a ≤ 100000000 by omega) (show b ≤ 100000000 by omega)
  omega

/-- Exactly this many distinct normalized sums arise from this single product.
Every corresponding original input is above the cutoff and has the required two primes. -/
theorem certified_family :
    let m : ℕ := 11133551032220629355453523124015877441589896948887828374553288496100
    let S := m.divisors.image (fun d => 3 * (d + m / d))
    S.card = 43584805013 ∧
    ∀ n ∈ S, 100000000 < n ∧ 3 ∣ n ∧
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧ (2 * x * y - 1).Prime := by
  intro m S
  constructor
  · have lo := count_sums m
    have hi := count_sums_upper (m := m) (u := 3336697623732277805491350682632810) (by decide) (by decide)
    change m.divisors.card ≤ 2 * S.card at lo
    change 2 * (S.card - 1) ≤ m.divisors.card at hi
    have hc : m.divisors.card = 87169610025 := divisor_count
    omega
  · intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    let b := m / a
    have hm : a * b = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
    have ha' := Nat.pos_of_mem_divisors ha
    have hb : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hm.trans_ne (by decide : m ≠ 0)))
    obtain ⟨hbound, hp, hq⟩ := from_product hm
    have hcenter : 2 * (3 * a) * (3 * b) = 18 * a * b := by ring
    exact ⟨hbound, ⟨a + b, rfl⟩, 3 * a, 3 * b, by omega, by omega, by dsimp [b]; omega,
      hcenter.symm ▸ hp, hcenter.symm ▸ hq⟩


private theorem modular_decode {L : ℕ} (hL : 0 < L) (d x : ℕ) (hd : d ∈ L.divisors) :
    (9*L*x+d) % (9*L) = d := by
  have hle := Nat.le_of_dvd hL (Nat.dvd_of_mem_divisors hd)
  simp [Nat.add_mod, Nat.mod_eq_of_lt (show d < 9*L by omega)]

/-- Membership can be checked with one remainder and a test for each multiplier. -/
theorem modular_family_iff (L : ℕ) (hL : 0 < L) (T : Finset ℕ) (n : ℕ) :
    n ∈ (T ×ˢ L.divisors).image (fun z => 9*L*(z.1^2*(L/z.2))+z.2) ↔
    (let d := n%(9*L)
     ∃ t ∈ T, d ∣ L ∧ n=9*L*(t^2*(L/d))+d) := by
  constructor
  · intro hn
    obtain ⟨⟨t,d⟩,hz,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨ht,hd⟩ := Finset.mem_product.mp hz
    dsimp only
    rw [modular_decode hL d _ hd]
    exact ⟨t,ht,Nat.dvd_of_mem_divisors hd,rfl⟩
  · rintro ⟨t,ht,hd,he⟩
    exact Finset.mem_image.mpr ⟨(t,n%(9*L)),Finset.mem_product.mpr
      ⟨ht,Nat.mem_divisors.mpr ⟨hd,hL.ne'⟩⟩,he.symm⟩

/-- The remainder modulo 9L recovers the divisor. Once the divisor is known,
the quotient determines the positive square multiplier. Thus different
centers in the family never produce the same input. -/
theorem modular_family_card (L : ℕ) (hL : 0 < L) (T : Finset ℕ) :
    ((T ×ˢ L.divisors).image (fun z => 9*L*(z.1^2*(L/z.2))+z.2)).card =
      T.card * L.divisors.card := by
  rw [Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨t,d⟩ hx ⟨u,e⟩ hy h
  obtain ⟨_,hd⟩ := Finset.mem_product.mp hx
  obtain ⟨_,he⟩ := Finset.mem_product.mp hy
  change 9*L*(t^2*(L/d))+d = 9*L*(u^2*(L/e))+e at h
  have hde : d=e := by
    have eq := congrArg (fun n => n%(9*L)) h
    simpa only [modular_decode hL d _ hd, modular_decode hL e _ he] using eq
  subst e
  have hq := Nat.div_pos (Nat.le_of_dvd hL (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
  have hsq : t^2=u^2 := Nat.eq_of_mul_eq_mul_right hq
    (Nat.eq_of_mul_eq_mul_left (show 0 < 9*L by omega) (Nat.add_right_cancel h))
  have ht : t=u := Nat.mul_self_inj.mp (by simpa [pow_two] using hsq)
  simp [ht]

/-- Every member of the modular family has a normalized twin witness above
the cutoff, provided that the indicated centers have twin primes. -/
theorem modular_family_witness (L : ℕ) (hL : 100000000 < L) (h3 : ¬ 3 ∣ L) (T : Finset ℕ)
    (primes : ∀ t ∈ T, 0 < t ∧ (18*(L*t)^2+1).Prime ∧ (18*(L*t)^2-1).Prime)
    {n : ℕ} (hn : n ∈ (T ×ˢ L.divisors).image (fun z => 9*L*(z.1^2*(L/z.2))+z.2)) :
    100000300 < n ∧ ¬ 3 ∣ n ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n=3*a+b ∧
      (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  obtain ⟨⟨t,d⟩,hz,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨ht,hd⟩ := Finset.mem_product.mp hz
  obtain ⟨htpos,hp,hm⟩ := primes t ht
  have hdvd := Nat.dvd_of_mem_divisors hd
  have hdpos := Nat.pos_of_mem_divisors hd
  have hdiv := Nat.div_mul_cancel hdvd
  have hq := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
  have hy : 0 < t^2*(L/d) := by positivity
  have hbound := Nat.le_mul_of_pos_right (9*L) hy
  let a := 3*L*(t^2*(L/d))
  have hcenter : 6*a*d=18*(L*t)^2 := by
    calc
      6*a*d = 18*L*t^2*((L/d)*d) := by dsimp [a]; ring
      _ = _ := by rw [hdiv]; ring
  change 100000300 < 9*L*(t^2*(L/d))+d ∧ ¬ 3 ∣ 9*L*(t^2*(L/d))+d ∧ _
  refine ⟨by omega, ?_, a,d,by dsimp [a]; positivity,hdpos,?_,hcenter.symm ▸ hp,hcenter.symm ▸ hm⟩
  · have he : 9*L*(t^2*(L/d))=3*a := by dsimp [a]; ring
    rw [he]; intro h; exact h3 ((show 3 ∣ d by omega).trans hdvd)
  · dsimp [a]; ring

/-- Direct witness from the decoded positive divisor and a certified multiplier. -/
private theorem decoded_witness {L t d n : ℕ} (hL : 0 < L) (hd : d ∣ L)
    (heq : n=9*L*(t^2*(L/d))+d)
    (hp : 0 < t ∧ (18*(L*t)^2+1).Prime ∧ (18*(L*t)^2-1).Prime) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n=3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  let a := 3*L*(t^2*(L/d))
  have hdpos := Nat.pos_of_dvd_of_pos hd hL
  have hq := Nat.div_pos (Nat.le_of_dvd hL hd) hdpos
  have ht := hp.1
  have hcenter : 6*a*d=18*(L*t)^2 := by
    calc
      6*a*d = 18*L*t^2*((L/d)*d) := by dsimp [a]; ring
      _ = _ := by rw [Nat.div_mul_cancel hd]; ring
  refine ⟨a,d,by dsimp [a]; positivity,hdpos,?_,hcenter.symm ▸ hp.2.1,hcenter.symm ▸ hp.2.2⟩
  rw [heq]; dsimp [a]; ring




private theorem binpow_eq {M : Type*} [Monoid M] (n : ℕ) (g : M) : npowBinRec n g = g^n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

/-- A Lucas certificate in which factors carry primality proofs. Binary
exponentiation keeps all arithmetic inside the residue ring. -/
private theorem checked_lucas (p g : ℕ) (fs : List ({q : ℕ // q.Prime} × ℕ))
    (checks : (decide (p-1=(fs.map (fun f => f.1.val^f.2)).prod) &&
      decide (npowBinRec (p-1) (g : ZMod p) = 1) &&
      fs.all (fun f => decide (npowBinRec ((p-1)/f.1.val) (g : ZMod p) ≠ 1))) = true) :
    p.Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
  obtain ⟨⟨hf,hpow⟩,ht⟩ := checks
  apply prime_by_order p g (fs.map fun f => (f.1.val,f.2))
  · simpa [List.map_map, Function.comp_def] using hf
  · simpa only [binpow_eq] using hpow
  · intro f h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact ⟨z.1.property, by simpa only [decide_eq_true_eq,binpow_eq] using List.all_eq_true.mp ht z hz⟩



namespace NonmultipleCertificates


private theorem c0 : Nat.Prime 2 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c1 : Nat.Prime 3 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c2 : Nat.Prime 5 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c3 : Nat.Prime 7 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c4 : Nat.Prime 11 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c5 : Nat.Prime 13 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c6 : Nat.Prime 17 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c7 : Nat.Prime 19 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c8 : Nat.Prime 23 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c9 : Nat.Prime 29 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c10 : Nat.Prime 31 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c11 : Nat.Prime 37 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c12 : Nat.Prime 41 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c13 : Nat.Prime 43 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c14 : Nat.Prime 47 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c15 : Nat.Prime 53 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c16 : Nat.Prime 59 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c17 : Nat.Prime 61 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c18 : Nat.Prime 67 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c19 : Nat.Prime 71 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c20 : Nat.Prime 73 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c21 : Nat.Prime 79 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c22 : Nat.Prime 83 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c23 : Nat.Prime 89 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c24 : Nat.Prime 97 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c25 : Nat.Prime 101 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c26 : Nat.Prime 103 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c27 : Nat.Prime 107 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c28 : Nat.Prime 109 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c29 : Nat.Prime 113 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c30 : Nat.Prime 127 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c31 : Nat.Prime 131 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c32 : Nat.Prime 137 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c33 : Nat.Prime 139 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c34 : Nat.Prime 149 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c35 : Nat.Prime 151 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c36 : Nat.Prime 157 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c37 : Nat.Prime 163 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c38 : Nat.Prime 167 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c39 : Nat.Prime 173 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c40 : Nat.Prime 179 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c41 : Nat.Prime 181 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c42 : Nat.Prime 191 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c43 : Nat.Prime 193 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c44 : Nat.Prime 197 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c45 : Nat.Prime 199 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c46 : Nat.Prime 211 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c47 : Nat.Prime 223 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c48 : Nat.Prime 227 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c49 : Nat.Prime 229 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c50 : Nat.Prime 233 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c51 : Nat.Prime 239 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c52 : Nat.Prime 241 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c53 : Nat.Prime 251 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c54 : Nat.Prime 257 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c55 : Nat.Prime 263 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c56 : Nat.Prime 269 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c57 : Nat.Prime 271 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c58 : Nat.Prime 277 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c59 : Nat.Prime 281 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c60 : Nat.Prime 283 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c61 : Nat.Prime 293 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c62 : Nat.Prime 307 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c63 : Nat.Prime 311 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c64 : Nat.Prime 313 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c65 : Nat.Prime 317 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c66 : Nat.Prime 331 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c67 : Nat.Prime 337 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c68 : Nat.Prime 347 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c69 : Nat.Prime 353 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c70 : Nat.Prime 367 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c71 : Nat.Prime 373 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c72 : Nat.Prime 379 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c73 : Nat.Prime 383 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c74 : Nat.Prime 389 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c75 : Nat.Prime 397 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c76 : Nat.Prime 401 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c77 : Nat.Prime 409 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c78 : Nat.Prime 419 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c79 : Nat.Prime 421 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c80 : Nat.Prime 431 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c81 : Nat.Prime 439 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c82 : Nat.Prime 443 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c83 : Nat.Prime 449 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c84 : Nat.Prime 457 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c85 : Nat.Prime 461 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c86 : Nat.Prime 463 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c87 : Nat.Prime 467 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c88 : Nat.Prime 479 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c89 : Nat.Prime 487 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c90 : Nat.Prime 491 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c91 : Nat.Prime 499 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c92 : Nat.Prime 503 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c93 : Nat.Prime 521 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c94 : Nat.Prime 523 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c95 : Nat.Prime 541 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c96 : Nat.Prime 557 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c97 : Nat.Prime 563 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c98 : Nat.Prime 569 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c99 : Nat.Prime 571 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c100 : Nat.Prime 577 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c101 : Nat.Prime 587 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c102 : Nat.Prime 593 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c103 : Nat.Prime 599 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c104 : Nat.Prime 607 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c105 : Nat.Prime 613 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c106 : Nat.Prime 617 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c107 : Nat.Prime 619 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c108 : Nat.Prime 641 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c109 : Nat.Prime 643 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c110 : Nat.Prime 647 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c111 : Nat.Prime 659 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c112 : Nat.Prime 661 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c113 : Nat.Prime 673 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c114 : Nat.Prime 677 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c115 : Nat.Prime 683 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c116 : Nat.Prime 691 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c117 : Nat.Prime 701 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c118 : Nat.Prime 709 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c119 : Nat.Prime 719 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c120 : Nat.Prime 727 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c121 : Nat.Prime 733 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c122 : Nat.Prime 739 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c123 : Nat.Prime 743 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c124 : Nat.Prime 751 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c125 : Nat.Prime 757 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c126 : Nat.Prime 761 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c127 : Nat.Prime 769 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c128 : Nat.Prime 773 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c129 : Nat.Prime 787 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c130 : Nat.Prime 809 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c131 : Nat.Prime 821 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c132 : Nat.Prime 823 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c133 : Nat.Prime 829 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c134 : Nat.Prime 857 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c135 : Nat.Prime 859 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c136 : Nat.Prime 863 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c137 : Nat.Prime 881 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c138 : Nat.Prime 883 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c139 : Nat.Prime 887 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c140 : Nat.Prime 911 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c141 : Nat.Prime 919 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c142 : Nat.Prime 929 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c143 : Nat.Prime 937 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c144 : Nat.Prime 967 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c145 : Nat.Prime 971 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c146 : Nat.Prime 977 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c147 : Nat.Prime 991 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c148 : Nat.Prime 997 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c149 : Nat.Prime 1009 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c150 : Nat.Prime 1013 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c151 : Nat.Prime 1021 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c152 : Nat.Prime 1031 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c153 : Nat.Prime 1039 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c154 : Nat.Prime 1049 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c155 : Nat.Prime 1061 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c156 : Nat.Prime 1069 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c157 : Nat.Prime 1087 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c158 : Nat.Prime 1093 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c159 : Nat.Prime 1097 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c160 : Nat.Prime 1103 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c161 : Nat.Prime 1117 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c162 : Nat.Prime 1123 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c163 : Nat.Prime 1129 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c164 : Nat.Prime 1151 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c165 : Nat.Prime 1171 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c166 : Nat.Prime 1181 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c167 : Nat.Prime 1187 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c168 : Nat.Prime 1193 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c169 : Nat.Prime 1201 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c170 : Nat.Prime 1223 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c171 : Nat.Prime 1229 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c172 : Nat.Prime 1277 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c173 : Nat.Prime 1279 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c174 : Nat.Prime 1289 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c175 : Nat.Prime 1303 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c176 : Nat.Prime 1307 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c177 : Nat.Prime 1327 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c178 : Nat.Prime 1367 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c179 : Nat.Prime 1373 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c180 : Nat.Prime 1381 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c181 : Nat.Prime 1409 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c182 : Nat.Prime 1423 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c183 : Nat.Prime 1427 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c184 : Nat.Prime 1429 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c185 : Nat.Prime 1433 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c186 : Nat.Prime 1439 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c187 : Nat.Prime 1447 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c188 : Nat.Prime 1451 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c189 : Nat.Prime 1453 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c190 : Nat.Prime 1459 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c191 : Nat.Prime 1481 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c192 : Nat.Prime 1483 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c193 : Nat.Prime 1487 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c194 : Nat.Prime 1489 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c195 : Nat.Prime 1493 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c196 : Nat.Prime 1499 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c197 : Nat.Prime 1523 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c198 : Nat.Prime 1531 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c199 : Nat.Prime 1543 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c200 : Nat.Prime 1567 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c201 : Nat.Prime 1571 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c202 : Nat.Prime 1583 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c203 : Nat.Prime 1597 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c204 : Nat.Prime 1601 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c205 : Nat.Prime 1613 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c206 : Nat.Prime 1619 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c207 : Nat.Prime 1621 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c208 : Nat.Prime 1627 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c209 : Nat.Prime 1667 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c210 : Nat.Prime 1669 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c211 : Nat.Prime 1697 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c212 : Nat.Prime 1699 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c213 : Nat.Prime 1709 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c214 : Nat.Prime 1721 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c215 : Nat.Prime 1723 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c216 : Nat.Prime 1753 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c217 : Nat.Prime 1801 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c218 : Nat.Prime 1831 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c219 : Nat.Prime 1873 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c220 : Nat.Prime 1889 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c221 : Nat.Prime 1901 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c222 : Nat.Prime 1913 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c223 : Nat.Prime 1931 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c224 : Nat.Prime 1951 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c225 : Nat.Prime 1973 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c226 : Nat.Prime 1979 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c227 : Nat.Prime 1999 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c228 : Nat.Prime 2011 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c229 : Nat.Prime 2027 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c230 : Nat.Prime 2029 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c231 : Nat.Prime 2039 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c232 : Nat.Prime 2053 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c233 : Nat.Prime 2129 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c234 : Nat.Prime 2131 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c235 : Nat.Prime 2141 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c236 : Nat.Prime 2161 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c237 : Nat.Prime 2207 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c238 : Nat.Prime 2213 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c239 : Nat.Prime 2221 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c240 : Nat.Prime 2239 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c241 : Nat.Prime 2267 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c242 : Nat.Prime 2273 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c243 : Nat.Prime 2281 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c244 : Nat.Prime 2293 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c245 : Nat.Prime 2309 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c246 : Nat.Prime 2339 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c247 : Nat.Prime 2371 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c248 : Nat.Prime 2417 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c249 : Nat.Prime 2459 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c250 : Nat.Prime 2467 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c251 : Nat.Prime 2473 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c252 : Nat.Prime 2531 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c253 : Nat.Prime 2539 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c254 : Nat.Prime 2557 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c255 : Nat.Prime 2671 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c256 : Nat.Prime 2707 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c257 : Nat.Prime 2713 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c258 : Nat.Prime 2719 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c259 : Nat.Prime 2729 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c260 : Nat.Prime 2731 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c261 : Nat.Prime 2843 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c262 : Nat.Prime 2851 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c263 : Nat.Prime 2857 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c264 : Nat.Prime 2879 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c265 : Nat.Prime 2887 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c266 : Nat.Prime 2897 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c267 : Nat.Prime 2909 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c268 : Nat.Prime 2917 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c269 : Nat.Prime 2963 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c270 : Nat.Prime 3001 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c271 : Nat.Prime 3061 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c272 : Nat.Prime 3083 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c273 : Nat.Prime 3089 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c274 : Nat.Prime 3109 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c275 : Nat.Prime 3121 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c276 : Nat.Prime 3137 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c277 : Nat.Prime 3221 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c278 : Nat.Prime 3251 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c279 : Nat.Prime 3259 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c280 : Nat.Prime 3299 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c281 : Nat.Prime 3313 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c282 : Nat.Prime 3371 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c283 : Nat.Prime 3433 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c284 : Nat.Prime 3461 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c285 : Nat.Prime 3463 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c286 : Nat.Prime 3491 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c287 : Nat.Prime 3511 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c288 : Nat.Prime 3557 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c289 : Nat.Prime 3617 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c290 : Nat.Prime 3623 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c291 : Nat.Prime 3631 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c292 : Nat.Prime 3637 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c293 : Nat.Prime 3643 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c294 : Nat.Prime 3677 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c295 : Nat.Prime 3697 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c296 : Nat.Prime 3709 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c297 : Nat.Prime 3719 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c298 : Nat.Prime 3727 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c299 : Nat.Prime 3797 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c300 : Nat.Prime 3803 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c301 : Nat.Prime 3823 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c302 : Nat.Prime 3863 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c303 : Nat.Prime 3919 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c304 : Nat.Prime 3931 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c305 : Nat.Prime 4007 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c306 : Nat.Prime 4049 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c307 : Nat.Prime 4057 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c308 : Nat.Prime 4091 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c309 : Nat.Prime 4177 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c310 : Nat.Prime 4243 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c311 : Nat.Prime 4253 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c312 : Nat.Prime 4357 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c313 : Nat.Prime 4363 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c314 : Nat.Prime 4391 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c315 : Nat.Prime 4517 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c316 : Nat.Prime 4603 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c317 : Nat.Prime 4721 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c318 : Nat.Prime 4801 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c319 : Nat.Prime 4817 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c320 : Nat.Prime 4889 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c321 : Nat.Prime 4967 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c322 : Nat.Prime 4993 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c323 : Nat.Prime 4999 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c324 : Nat.Prime 5003 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c325 : Nat.Prime 5009 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c326 : Nat.Prime 5051 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c327 : Nat.Prime 5107 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c328 : Nat.Prime 5113 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c329 : Nat.Prime 5119 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c330 : Nat.Prime 5189 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c331 : Nat.Prime 5197 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c332 : Nat.Prime 5279 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c333 : Nat.Prime 5323 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c334 : Nat.Prime 5347 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c335 : Nat.Prime 5351 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c336 : Nat.Prime 5387 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c337 : Nat.Prime 5399 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c338 : Nat.Prime 5437 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c339 : Nat.Prime 5441 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c340 : Nat.Prime 5449 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c341 : Nat.Prime 5527 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c342 : Nat.Prime 5531 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c343 : Nat.Prime 5573 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c344 : Nat.Prime 5639 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c345 : Nat.Prime 5651 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c346 : Nat.Prime 5659 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c347 : Nat.Prime 5779 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c348 : Nat.Prime 5783 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c349 : Nat.Prime 5801 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c350 : Nat.Prime 5807 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c351 : Nat.Prime 5881 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c352 : Nat.Prime 5939 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c353 : Nat.Prime 5987 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c354 : Nat.Prime 6047 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c355 : Nat.Prime 6053 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c356 : Nat.Prime 6101 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c357 : Nat.Prime 6131 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c358 : Nat.Prime 6247 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c359 : Nat.Prime 6323 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c360 : Nat.Prime 6353 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c361 : Nat.Prime 6529 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c362 : Nat.Prime 6569 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c363 : Nat.Prime 6571 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c364 : Nat.Prime 6577 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c365 : Nat.Prime 6803 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c366 : Nat.Prime 6827 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c367 : Nat.Prime 6833 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c368 : Nat.Prime 6857 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c369 : Nat.Prime 7193 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c370 : Nat.Prime 7297 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c371 : Nat.Prime 7309 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c372 : Nat.Prime 7369 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c373 : Nat.Prime 7393 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c374 : Nat.Prime 7529 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c375 : Nat.Prime 7547 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c376 : Nat.Prime 7559 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c377 : Nat.Prime 7591 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c378 : Nat.Prime 7699 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c379 : Nat.Prime 7717 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c380 : Nat.Prime 7723 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c381 : Nat.Prime 7727 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c382 : Nat.Prime 7823 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c383 : Nat.Prime 7879 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c384 : Nat.Prime 8059 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c385 : Nat.Prime 8117 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c386 : Nat.Prime 8171 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c387 : Nat.Prime 8297 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c388 : Nat.Prime 8389 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c389 : Nat.Prime 8431 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c390 : Nat.Prime 8447 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c391 : Nat.Prime 8461 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c392 : Nat.Prime 8923 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c393 : Nat.Prime 8963 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c394 : Nat.Prime 9181 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c395 : Nat.Prime 9203 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c396 : Nat.Prime 9337 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c397 : Nat.Prime 9413 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c398 : Nat.Prime 9467 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c399 : Nat.Prime 9719 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c400 : Nat.Prime 9721 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c401 : Nat.Prime 9851 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c402 : Nat.Prime 9901 := by
  apply Nat.prime_def_minFac.mpr; decide +kernel

private theorem c403 : Nat.Prime 10061 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c92⟩, 1)] (by decide +kernel)

private theorem c404 : Nat.Prime 10091 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c149⟩, 1)] (by decide +kernel)

private theorem c405 : Nat.Prime 10103 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c326⟩, 1)] (by decide +kernel)

private theorem c406 : Nat.Prime 10253 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c4⟩, 1), (⟨_, c50⟩, 1)] (by decide +kernel)

private theorem c407 : Nat.Prime 10313 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c174⟩, 1)] (by decide +kernel)

private theorem c408 : Nat.Prime 10337 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c6⟩, 1), (⟨_, c7⟩, 1)] (by decide +kernel)

private theorem c409 : Nat.Prime 10531 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 4), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1)] (by decide +kernel)

private theorem c410 : Nat.Prime 10613 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c72⟩, 1)] (by decide +kernel)

private theorem c411 : Nat.Prime 10883 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c339⟩, 1)] (by decide +kernel)

private theorem c412 : Nat.Prime 10979 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c91⟩, 1)] (by decide +kernel)

private theorem c413 : Nat.Prime 11057 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c116⟩, 1)] (by decide +kernel)

private theorem c414 : Nat.Prime 11117 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c75⟩, 1)] (by decide +kernel)

private theorem c415 : Nat.Prime 11173 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c7⟩, 1)] (by decide +kernel)

private theorem c416 : Nat.Prime 11197 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c63⟩, 1)] (by decide +kernel)

private theorem c417 : Nat.Prime 11261 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c97⟩, 1)] (by decide +kernel)

private theorem c418 : Nat.Prime 11299 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c56⟩, 1)] (by decide +kernel)

private theorem c419 : Nat.Prime 11329 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c16⟩, 1)] (by decide +kernel)

private theorem c420 : Nat.Prime 11497 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c88⟩, 1)] (by decide +kernel)

private theorem c421 : Nat.Prime 11633 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c120⟩, 1)] (by decide +kernel)

private theorem c422 : Nat.Prime 11731 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c8⟩, 1)] (by decide +kernel)

private theorem c423 : Nat.Prime 11789 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c79⟩, 1)] (by decide +kernel)

private theorem c424 : Nat.Prime 11839 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c225⟩, 1)] (by decide +kernel)

private theorem c425 : Nat.Prime 11909 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c5⟩, 1), (⟨_, c49⟩, 1)] (by decide +kernel)

private theorem c426 : Nat.Prime 11933 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c7⟩, 1), (⟨_, c36⟩, 1)] (by decide +kernel)

private theorem c427 : Nat.Prime 12049 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c53⟩, 1)] (by decide +kernel)

private theorem c428 : Nat.Prime 12263 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c357⟩, 1)] (by decide +kernel)

private theorem c429 : Nat.Prime 12589 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c154⟩, 1)] (by decide +kernel)

private theorem c430 : Nat.Prime 12791 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c173⟩, 1)] (by decide +kernel)

private theorem c431 : Nat.Prime 12893 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c4⟩, 1), (⟨_, c61⟩, 1)] (by decide +kernel)

private theorem c432 : Nat.Prime 12907 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c51⟩, 1)] (by decide +kernel)

private theorem c433 : Nat.Prime 12953 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c206⟩, 1)] (by decide +kernel)

private theorem c434 : Nat.Prime 12959 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c7⟩, 1), (⟨_, c10⟩, 1)] (by decide +kernel)

private theorem c435 : Nat.Prime 13001 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 3), (⟨_, c5⟩, 1)] (by decide +kernel)

private theorem c436 : Nat.Prime 13159 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c6⟩, 1), (⟨_, c13⟩, 1)] (by decide +kernel)

private theorem c437 : Nat.Prime 13487 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c105⟩, 1)] (by decide +kernel)

private theorem c438 : Nat.Prime 13627 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c125⟩, 1)] (by decide +kernel)

private theorem c439 : Nat.Prime 13687 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c243⟩, 1)] (by decide +kernel)

private theorem c440 : Nat.Prime 13807 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c5⟩, 1), (⟨_, c16⟩, 1)] (by decide +kernel)

private theorem c441 : Nat.Prime 13859 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 2), (⟨_, c12⟩, 1)] (by decide +kernel)

private theorem c442 : Nat.Prime 13913 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c11⟩, 1), (⟨_, c14⟩, 1)] (by decide +kernel)

private theorem c443 : Nat.Prime 14387 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c369⟩, 1)] (by decide +kernel)

private theorem c444 : Nat.Prime 14503 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c248⟩, 1)] (by decide +kernel)

private theorem c445 : Nat.Prime 14537 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c8⟩, 1), (⟨_, c21⟩, 1)] (by decide +kernel)

private theorem c446 : Nat.Prime 14549 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c292⟩, 1)] (by decide +kernel)

private theorem c447 : Nat.Prime 14831 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c192⟩, 1)] (by decide +kernel)

private theorem c448 : Nat.Prime 15233 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 7), (⟨_, c3⟩, 1), (⟨_, c6⟩, 1)] (by decide +kernel)

private theorem c449 : Nat.Prime 15361 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 10), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1)] (by decide +kernel)

private theorem c450 : Nat.Prime 15373 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c17⟩, 1)] (by decide +kernel)

private theorem c451 : Nat.Prime 15377 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c10⟩, 2)] (by decide +kernel)

private theorem c452 : Nat.Prime 15583 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c15⟩, 1)] (by decide +kernel)

private theorem c453 : Nat.Prime 15601 :=
  checked_lucas _ 23 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c5⟩, 1)] (by decide +kernel)

private theorem c454 : Nat.Prime 15647 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c382⟩, 1)] (by decide +kernel)

private theorem c455 : Nat.Prime 16229 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c307⟩, 1)] (by decide +kernel)

private theorem c456 : Nat.Prime 16253 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c6⟩, 1), (⟨_, c51⟩, 1)] (by decide +kernel)

private theorem c457 : Nat.Prime 16381 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1)] (by decide +kernel)

private theorem c458 : Nat.Prime 16573 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c180⟩, 1)] (by decide +kernel)

private theorem c459 : Nat.Prime 16759 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c3⟩, 2), (⟨_, c7⟩, 1)] (by decide +kernel)

private theorem c460 : Nat.Prime 17053 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c9⟩, 1)] (by decide +kernel)

private theorem c461 : Nat.Prime 17231 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c215⟩, 1)] (by decide +kernel)

private theorem c462 : Nat.Prime 17467 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c12⟩, 1), (⟨_, c19⟩, 1)] (by decide +kernel)

private theorem c463 : Nat.Prime 17609 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c10⟩, 1), (⟨_, c19⟩, 1)] (by decide +kernel)

private theorem c464 : Nat.Prime 17863 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c49⟩, 1)] (by decide +kernel)

private theorem c465 : Nat.Prime 17929 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 3), (⟨_, c22⟩, 1)] (by decide +kernel)

private theorem c466 : Nat.Prime 18181 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c25⟩, 1)] (by decide +kernel)

private theorem c467 : Nat.Prime 18379 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c151⟩, 1)] (by decide +kernel)

private theorem c468 : Nat.Prime 18427 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c11⟩, 1), (⟨_, c22⟩, 1)] (by decide +kernel)

private theorem c469 : Nat.Prime 18457 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c127⟩, 1)] (by decide +kernel)

private theorem c470 : Nat.Prime 18691 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c23⟩, 1)] (by decide +kernel)

private theorem c471 : Nat.Prime 18797 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c11⟩, 1), (⟨_, c30⟩, 1)] (by decide +kernel)

private theorem c472 : Nat.Prime 18911 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c10⟩, 1), (⟨_, c17⟩, 1)] (by decide +kernel)

private theorem c473 : Nat.Prime 18913 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c44⟩, 1)] (by decide +kernel)

private theorem c474 : Nat.Prime 19417 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c130⟩, 1)] (by decide +kernel)

private theorem c475 : Nat.Prime 19603 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 4), (⟨_, c4⟩, 2)] (by decide +kernel)

private theorem c476 : Nat.Prime 19861 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c66⟩, 1)] (by decide +kernel)

private theorem c477 : Nat.Prime 20123 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c403⟩, 1)] (by decide +kernel)

private theorem c478 : Nat.Prime 20183 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c404⟩, 1)] (by decide +kernel)

private theorem c479 : Nat.Prime 20333 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c5⟩, 1), (⟨_, c6⟩, 1), (⟨_, c8⟩, 1)] (by decide +kernel)

private theorem c480 : Nat.Prime 20477 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c329⟩, 1)] (by decide +kernel)

private theorem c481 : Nat.Prime 20627 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c407⟩, 1)] (by decide +kernel)

private theorem c482 : Nat.Prime 20771 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c10⟩, 1), (⟨_, c18⟩, 1)] (by decide +kernel)

private theorem c483 : Nat.Prime 20849 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c175⟩, 1)] (by decide +kernel)

private theorem c484 : Nat.Prime 20887 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c16⟩, 2)] (by decide +kernel)

private theorem c485 : Nat.Prime 20903 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c195⟩, 1)] (by decide +kernel)

private theorem c486 : Nat.Prime 21023 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c8⟩, 1), (⟨_, c84⟩, 1)] (by decide +kernel)

private theorem c487 : Nat.Prime 21149 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c6⟩, 1), (⟨_, c63⟩, 1)] (by decide +kernel)

private theorem c488 : Nat.Prime 21863 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c109⟩, 1)] (by decide +kernel)

private theorem c489 : Nat.Prime 22093 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c55⟩, 1)] (by decide +kernel)

private theorem c490 : Nat.Prime 22349 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c11⟩, 1), (⟨_, c35⟩, 1)] (by decide +kernel)

private theorem c491 : Nat.Prime 22391 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c240⟩, 1)] (by decide +kernel)

private theorem c492 : Nat.Prime 22481 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c2⟩, 1), (⟨_, c59⟩, 1)] (by decide +kernel)

private theorem c493 : Nat.Prime 22859 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c153⟩, 1)] (by decide +kernel)

private theorem c494 : Nat.Prime 22907 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c137⟩, 1)] (by decide +kernel)

private theorem c495 : Nat.Prime 23773 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c60⟩, 1)] (by decide +kernel)

private theorem c496 : Nat.Prime 24043 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c305⟩, 1)] (by decide +kernel)

private theorem c497 : Nat.Prime 24421 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c11⟩, 1)] (by decide +kernel)

private theorem c498 : Nat.Prime 24469 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c231⟩, 1)] (by decide +kernel)

private theorem c499 : Nat.Prime 24671 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c250⟩, 1)] (by decide +kernel)

private theorem c500 : Nat.Prime 24809 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c82⟩, 1)] (by decide +kernel)

private theorem c501 : Nat.Prime 24989 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c358⟩, 1)] (by decide +kernel)

private theorem c502 : Nat.Prime 25733 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c141⟩, 1)] (by decide +kernel)

private theorem c503 : Nat.Prime 25951 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c39⟩, 1)] (by decide +kernel)

private theorem c504 : Nat.Prime 26309 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c364⟩, 1)] (by decide +kernel)

private theorem c505 : Nat.Prime 26701 :=
  checked_lucas _ 22 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c23⟩, 1)] (by decide +kernel)

private theorem c506 : Nat.Prime 27197 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c5⟩, 1), (⟨_, c94⟩, 1)] (by decide +kernel)

private theorem c507 : Nat.Prime 27749 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c147⟩, 1)] (by decide +kernel)

private theorem c508 : Nat.Prime 28181 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c181⟩, 1)] (by decide +kernel)

private theorem c509 : Nat.Prime 28571 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c263⟩, 1)] (by decide +kernel)

private theorem c510 : Nat.Prime 29663 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c447⟩, 1)] (by decide +kernel)

private theorem c511 : Nat.Prime 29671 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c8⟩, 1), (⟨_, c13⟩, 1)] (by decide +kernel)

private theorem c512 : Nat.Prime 29833 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c29⟩, 1)] (by decide +kernel)

private theorem c513 : Nat.Prime 30467 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c448⟩, 1)] (by decide +kernel)

private theorem c514 : Nat.Prime 30893 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c380⟩, 1)] (by decide +kernel)

private theorem c515 : Nat.Prime 31249 :=
  checked_lucas _ 23 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c10⟩, 1)] (by decide +kernel)

private theorem c516 : Nat.Prime 32237 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c384⟩, 1)] (by decide +kernel)

private theorem c517 : Nat.Prime 32569 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c8⟩, 1), (⟨_, c16⟩, 1)] (by decide +kernel)

private theorem c518 : Nat.Prime 33289 :=
  checked_lucas _ 29 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c7⟩, 1), (⟨_, c20⟩, 1)] (by decide +kernel)

private theorem c519 : Nat.Prime 33941 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c211⟩, 1)] (by decide +kernel)

private theorem c520 : Nat.Prime 33967 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c6⟩, 1), (⟨_, c11⟩, 1)] (by decide +kernel)

private theorem c521 : Nat.Prime 34019 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c20⟩, 1), (⟨_, c50⟩, 1)] (by decide +kernel)

private theorem c522 : Nat.Prime 34537 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c186⟩, 1)] (by decide +kernel)

private theorem c523 : Nat.Prime 34631 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c285⟩, 1)] (by decide +kernel)

private theorem c524 : Nat.Prime 35461 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c44⟩, 1)] (by decide +kernel)

private theorem c525 : Nat.Prime 35923 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c353⟩, 1)] (by decide +kernel)

private theorem c526 : Nat.Prime 36691 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c170⟩, 1)] (by decide +kernel)

private theorem c527 : Nat.Prime 37057 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c43⟩, 1)] (by decide +kernel)

private theorem c528 : Nat.Prime 37313 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 6), (⟨_, c4⟩, 1), (⟨_, c15⟩, 1)] (by decide +kernel)

private theorem c529 : Nat.Prime 38053 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c35⟩, 1)] (by decide +kernel)

private theorem c530 : Nat.Prime 38197 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c155⟩, 1)] (by decide +kernel)

private theorem c531 : Nat.Prime 38371 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c173⟩, 1)] (by decide +kernel)

private theorem c532 : Nat.Prime 38567 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c216⟩, 1)] (by decide +kernel)

private theorem c533 : Nat.Prime 39139 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c102⟩, 1)] (by decide +kernel)

private theorem c534 : Nat.Prime 40177 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 4), (⟨_, c10⟩, 1)] (by decide +kernel)

private theorem c535 : Nat.Prime 40529 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c6⟩, 1), (⟨_, c34⟩, 1)] (by decide +kernel)

private theorem c536 : Nat.Prime 41051 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c131⟩, 1)] (by decide +kernel)

private theorem c537 : Nat.Prime 41117 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c7⟩, 1), (⟨_, c95⟩, 1)] (by decide +kernel)

private theorem c538 : Nat.Prime 41131 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c84⟩, 1)] (by decide +kernel)

private theorem c539 : Nat.Prime 41771 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c309⟩, 1)] (by decide +kernel)

private theorem c540 : Nat.Prime 42083 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c15⟩, 1), (⟨_, c75⟩, 1)] (by decide +kernel)

private theorem c541 : Nat.Prime 43573 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c291⟩, 1)] (by decide +kernel)

private theorem c542 : Nat.Prime 44699 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c490⟩, 1)] (by decide +kernel)

private theorem c543 : Nat.Prime 44879 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c7⟩, 1), (⟨_, c166⟩, 1)] (by decide +kernel)

private theorem c544 : Nat.Prime 44959 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c16⟩, 1), (⟨_, c30⟩, 1)] (by decide +kernel)

private theorem c545 : Nat.Prime 44963 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c492⟩, 1)] (by decide +kernel)

private theorem c546 : Nat.Prime 45553 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c20⟩, 1)] (by decide +kernel)

private theorem c547 : Nat.Prime 46271 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c112⟩, 1)] (by decide +kernel)

private theorem c548 : Nat.Prime 48619 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c11⟩, 1), (⟨_, c20⟩, 1)] (by decide +kernel)

private theorem c549 : Nat.Prime 48733 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c10⟩, 1), (⟨_, c31⟩, 1)] (by decide +kernel)

private theorem c550 : Nat.Prime 49139 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c21⟩, 1), (⟨_, c63⟩, 1)] (by decide +kernel)

private theorem c551 : Nat.Prime 49603 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c166⟩, 1)] (by decide +kernel)

private theorem c552 : Nat.Prime 50131 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c96⟩, 1)] (by decide +kernel)

private theorem c553 : Nat.Prime 50627 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c194⟩, 1)] (by decide +kernel)

private theorem c554 : Nat.Prime 51151 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c4⟩, 1), (⟨_, c10⟩, 1)] (by decide +kernel)

private theorem c555 : Nat.Prime 51539 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c20⟩, 1), (⟨_, c69⟩, 1)] (by decide +kernel)

private theorem c556 : Nat.Prime 51659 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c8⟩, 1), (⟨_, c162⟩, 1)] (by decide +kernel)

private theorem c557 : Nat.Prime 51913 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c26⟩, 1)] (by decide +kernel)

private theorem c558 : Nat.Prime 52163 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c247⟩, 1)] (by decide +kernel)

private theorem c559 : Nat.Prime 53593 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c9⟩, 1)] (by decide +kernel)

private theorem c560 : Nat.Prime 55381 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1), (⟨_, c19⟩, 1)] (by decide +kernel)

private theorem c561 : Nat.Prime 56269 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c93⟩, 1)] (by decide +kernel)

private theorem c562 : Nat.Prime 56377 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 5), (⟨_, c9⟩, 1)] (by decide +kernel)

private theorem c563 : Nat.Prime 57143 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c509⟩, 1)] (by decide +kernel)

private theorem c564 : Nat.Prime 57637 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c204⟩, 1)] (by decide +kernel)

private theorem c565 : Nat.Prime 58013 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c444⟩, 1)] (by decide +kernel)

private theorem c566 : Nat.Prime 58309 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c13⟩, 1), (⟨_, c29⟩, 1)] (by decide +kernel)

private theorem c567 : Nat.Prime 58997 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 3), (⟨_, c13⟩, 1)] (by decide +kernel)

private theorem c568 : Nat.Prime 59467 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c15⟩, 1)] (by decide +kernel)

private theorem c569 : Nat.Prime 61843 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c143⟩, 1)] (by decide +kernel)

private theorem c570 : Nat.Prime 63857 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c5⟩, 1), (⟨_, c62⟩, 1)] (by decide +kernel)

private theorem c571 : Nat.Prime 65963 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c13⟩, 1), (⟨_, c16⟩, 1)] (by decide +kernel)

private theorem c572 : Nat.Prime 66293 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c458⟩, 1)] (by decide +kernel)

private theorem c573 : Nat.Prime 68041 :=
  checked_lucas _ 22 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 5), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1)] (by decide +kernel)

private theorem c574 : Nat.Prime 68213 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c460⟩, 1)] (by decide +kernel)

private theorem c575 : Nat.Prime 69259 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c6⟩, 1), (⟨_, c24⟩, 1)] (by decide +kernel)

private theorem c576 : Nat.Prime 69431 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c15⟩, 1), (⟨_, c31⟩, 1)] (by decide +kernel)

private theorem c577 : Nat.Prime 71359 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c212⟩, 1)] (by decide +kernel)

private theorem c578 : Nat.Prime 72101 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c26⟩, 1)] (by decide +kernel)

private theorem c579 : Nat.Prime 72229 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c86⟩, 1)] (by decide +kernel)

private theorem c580 : Nat.Prime 74203 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c22⟩, 1), (⟨_, c34⟩, 1)] (by decide +kernel)

private theorem c581 : Nat.Prime 76511 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c158⟩, 1)] (by decide +kernel)

private theorem c582 : Nat.Prime 78101 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 2), (⟨_, c4⟩, 1), (⟨_, c19⟩, 1)] (by decide +kernel)

private theorem c583 : Nat.Prime 78989 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 2), (⟨_, c5⟩, 1), (⟨_, c10⟩, 1)] (by decide +kernel)

private theorem c584 : Nat.Prime 80911 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c9⟩, 1), (⟨_, c10⟩, 1)] (by decide +kernel)

private theorem c585 : Nat.Prime 80923 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c437⟩, 1)] (by decide +kernel)

private theorem c586 : Nat.Prime 81943 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c224⟩, 1)] (by decide +kernel)

private theorem c587 : Nat.Prime 81967 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c7⟩, 1), (⟨_, c119⟩, 1)] (by decide +kernel)

private theorem c588 : Nat.Prime 86381 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c106⟩, 1)] (by decide +kernel)

private theorem c589 : Nat.Prime 87151 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c22⟩, 1)] (by decide +kernel)

private theorem c590 : Nat.Prime 88003 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c320⟩, 1)] (by decide +kernel)

private theorem c591 : Nat.Prime 90089 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c417⟩, 1)] (by decide +kernel)

private theorem c592 : Nat.Prime 90709 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c376⟩, 1)] (by decide +kernel)

private theorem c593 : Nat.Prime 92507 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c8⟩, 1), (⟨_, c228⟩, 1)] (by decide +kernel)

private theorem c594 : Nat.Prime 92993 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 6), (⟨_, c189⟩, 1)] (by decide +kernel)

private theorem c595 : Nat.Prime 95873 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 7), (⟨_, c3⟩, 1), (⟨_, c27⟩, 1)] (by decide +kernel)

private theorem c596 : Nat.Prime 96461 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c15⟩, 1)] (by decide +kernel)

private theorem c597 : Nat.Prime 96697 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c6⟩, 1), (⟨_, c21⟩, 1)] (by decide +kernel)

private theorem c598 : Nat.Prime 97771 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c279⟩, 1)] (by decide +kernel)

private theorem c599 : Nat.Prime 101833 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c310⟩, 1)] (by decide +kernel)

private theorem c600 : Nat.Prime 103079 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c555⟩, 1)] (by decide +kernel)

private theorem c601 : Nat.Prime 103093 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c4⟩, 2), (⟨_, c19⟩, 1)] (by decide +kernel)

private theorem c602 : Nat.Prime 103387 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c461⟩, 1)] (by decide +kernel)

private theorem c603 : Nat.Prime 104009 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c435⟩, 1)] (by decide +kernel)

private theorem c604 : Nat.Prime 107441 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c21⟩, 1)] (by decide +kernel)

private theorem c605 : Nat.Prime 108179 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c381⟩, 1)] (by decide +kernel)

private theorem c606 : Nat.Prime 109717 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c12⟩, 1), (⟨_, c47⟩, 1)] (by decide +kernel)

private theorem c607 : Nat.Prime 111143 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c17⟩, 1), (⟨_, c140⟩, 1)] (by decide +kernel)

private theorem c608 : Nat.Prime 111487 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c158⟩, 1)] (by decide +kernel)

private theorem c609 : Nat.Prime 113159 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c9⟩, 1), (⟨_, c224⟩, 1)] (by decide +kernel)

private theorem c610 : Nat.Prime 115331 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c7⟩, 1), (⟨_, c104⟩, 1)] (by decide +kernel)

private theorem c611 : Nat.Prime 116959 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c25⟩, 1), (⟨_, c43⟩, 1)] (by decide +kernel)

private theorem c612 : Nat.Prime 117619 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c475⟩, 1)] (by decide +kernel)

private theorem c613 : Nat.Prime 120739 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c477⟩, 1)] (by decide +kernel)

private theorem c614 : Nat.Prime 121507 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c55⟩, 1)] (by decide +kernel)

private theorem c615 : Nat.Prime 122953 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c14⟩, 1), (⟨_, c28⟩, 1)] (by decide +kernel)

private theorem c616 : Nat.Prime 123457 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c109⟩, 1)] (by decide +kernel)

private theorem c617 : Nat.Prime 125339 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c9⟩, 1), (⟨_, c236⟩, 1)] (by decide +kernel)

private theorem c618 : Nat.Prime 125387 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c19⟩, 1), (⟨_, c138⟩, 1)] (by decide +kernel)

private theorem c619 : Nat.Prime 126107 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c296⟩, 1)] (by decide +kernel)

private theorem c620 : Nat.Prime 130079 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c324⟩, 1)] (by decide +kernel)

private theorem c621 : Nat.Prime 134191 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c19⟩, 1)] (by decide +kernel)

private theorem c622 : Nat.Prime 138863 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c576⟩, 1)] (by decide +kernel)

private theorem c623 : Nat.Prime 138889 :=
  checked_lucas _ 38 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 3), (⟨_, c109⟩, 1)] (by decide +kernel)

private theorem c624 : Nat.Prime 139369 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c350⟩, 1)] (by decide +kernel)

private theorem c625 : Nat.Prime 141443 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c405⟩, 1)] (by decide +kernel)

private theorem c626 : Nat.Prime 142601 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 2), (⟨_, c8⟩, 1), (⟨_, c10⟩, 1)] (by decide +kernel)

private theorem c627 : Nat.Prime 144203 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c578⟩, 1)] (by decide +kernel)

private theorem c628 : Nat.Prime 145349 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c9⟩, 1), (⟨_, c40⟩, 1)] (by decide +kernel)

private theorem c629 : Nat.Prime 149759 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c7⟩, 1), (⟨_, c97⟩, 1)] (by decide +kernel)

private theorem c630 : Nat.Prime 152231 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1), (⟨_, c165⟩, 1)] (by decide +kernel)

private theorem c631 : Nat.Prime 154321 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c109⟩, 1)] (by decide +kernel)

private theorem c632 : Nat.Prime 154799 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c413⟩, 1)] (by decide +kernel)

private theorem c633 : Nat.Prime 155521 :=
  checked_lucas _ 34 [(⟨_, c0⟩, 7), (⟨_, c1⟩, 5), (⟨_, c2⟩, 1)] (by decide +kernel)

private theorem c634 : Nat.Prime 166667 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c38⟩, 1), (⟨_, c91⟩, 1)] (by decide +kernel)

private theorem c635 : Nat.Prime 167309 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c35⟩, 1), (⟨_, c58⟩, 1)] (by decide +kernel)

private theorem c636 : Nat.Prime 168067 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c396⟩, 1)] (by decide +kernel)

private theorem c637 : Nat.Prime 171233 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c335⟩, 1)] (by decide +kernel)

private theorem c638 : Nat.Prime 171793 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 2), (⟨_, c168⟩, 1)] (by decide +kernel)

private theorem c639 : Nat.Prime 174047 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c329⟩, 1)] (by decide +kernel)

private theorem c640 : Nat.Prime 178859 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c11⟩, 1), (⟨_, c248⟩, 1)] (by decide +kernel)

private theorem c641 : Nat.Prime 180179 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c591⟩, 1)] (by decide +kernel)

private theorem c642 : Nat.Prime 180503 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c431⟩, 1)] (by decide +kernel)

private theorem c643 : Nat.Prime 182057 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c278⟩, 1)] (by decide +kernel)

private theorem c644 : Nat.Prime 182887 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c37⟩, 1)] (by decide +kernel)

private theorem c645 : Nat.Prime 185813 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c4⟩, 1), (⟨_, c12⟩, 1), (⟨_, c26⟩, 1)] (by decide +kernel)

private theorem c646 : Nat.Prime 186229 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c122⟩, 1)] (by decide +kernel)

private theorem c647 : Nat.Prime 191747 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c595⟩, 1)] (by decide +kernel)

private theorem c648 : Nat.Prime 192923 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c596⟩, 1)] (by decide +kernel)

private theorem c649 : Nat.Prime 192961 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c18⟩, 1)] (by decide +kernel)

private theorem c650 : Nat.Prime 193423 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c516⟩, 1)] (by decide +kernel)

private theorem c651 : Nat.Prime 196181 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c100⟩, 1)] (by decide +kernel)

private theorem c652 : Nat.Prime 197369 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c499⟩, 1)] (by decide +kernel)

private theorem c653 : Nat.Prime 198413 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c551⟩, 1)] (by decide +kernel)

private theorem c654 : Nat.Prime 201547 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c416⟩, 1)] (by decide +kernel)

private theorem c655 : Nat.Prime 207041 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 6), (⟨_, c2⟩, 1), (⟨_, c110⟩, 1)] (by decide +kernel)

private theorem c656 : Nat.Prime 208333 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 4), (⟨_, c109⟩, 1)] (by decide +kernel)

private theorem c657 : Nat.Prime 208609 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c12⟩, 1), (⟨_, c15⟩, 1)] (by decide +kernel)

private theorem c658 : Nat.Prime 213349 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c8⟩, 1), (⟨_, c128⟩, 1)] (by decide +kernel)

private theorem c659 : Nat.Prime 217661 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c411⟩, 1)] (by decide +kernel)

private theorem c660 : Nat.Prime 225509 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c562⟩, 1)] (by decide +kernel)

private theorem c661 : Nat.Prime 229841 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c2⟩, 1), (⟨_, c5⟩, 2), (⟨_, c6⟩, 1)] (by decide +kernel)

private theorem c662 : Nat.Prime 232777 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c15⟩, 1), (⟨_, c17⟩, 1)] (by decide +kernel)

private theorem c663 : Nat.Prime 234977 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c3⟩, 1), (⟨_, c154⟩, 1)] (by decide +kernel)

private theorem c664 : Nat.Prime 235849 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c10⟩, 1), (⟨_, c65⟩, 1)] (by decide +kernel)

private theorem c665 : Nat.Prime 236407 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c10⟩, 2), (⟨_, c12⟩, 1)] (by decide +kernel)

private theorem c666 : Nat.Prime 237043 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c5⟩, 1), (⟨_, c150⟩, 1)] (by decide +kernel)

private theorem c667 : Nat.Prime 238729 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c3⟩, 3), (⟨_, c9⟩, 1)] (by decide +kernel)

private theorem c668 : Nat.Prime 246133 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c13⟩, 1), (⟨_, c15⟩, 1)] (by decide +kernel)

private theorem c669 : Nat.Prime 251231 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c11⟩, 1), (⟨_, c24⟩, 1)] (by decide +kernel)

private theorem c670 : Nat.Prime 254927 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c31⟩, 1), (⟨_, c33⟩, 1)] (by decide +kernel)

private theorem c671 : Nat.Prime 260417 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 6), (⟨_, c5⟩, 1), (⟨_, c64⟩, 1)] (by decide +kernel)

private theorem c672 : Nat.Prime 268817 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c15⟩, 1), (⟨_, c65⟩, 1)] (by decide +kernel)

private theorem c673 : Nat.Prime 270271 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1)] (by decide +kernel)

private theorem c674 : Nat.Prime 271003 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c10⟩, 2), (⟨_, c14⟩, 1)] (by decide +kernel)

private theorem c675 : Nat.Prime 275491 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c271⟩, 1)] (by decide +kernel)

private theorem c676 : Nat.Prime 277007 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c13⟩, 1), (⟨_, c277⟩, 1)] (by decide +kernel)

private theorem c677 : Nat.Prime 277859 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c23⟩, 1), (⟨_, c47⟩, 1)] (by decide +kernel)

private theorem c678 : Nat.Prime 290083 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c297⟩, 1)] (by decide +kernel)

private theorem c679 : Nat.Prime 294053 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c4⟩, 1), (⟨_, c12⟩, 1), (⟨_, c37⟩, 1)] (by decide +kernel)

private theorem c680 : Nat.Prime 300491 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c35⟩, 1), (⟨_, c45⟩, 1)] (by decide +kernel)

private theorem c681 : Nat.Prime 303029 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c4⟩, 1), (⟨_, c19⟩, 1), (⟨_, c24⟩, 1)] (by decide +kernel)

private theorem c682 : Nat.Prime 304459 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c111⟩, 1)] (by decide +kernel)

private theorem c683 : Nat.Prime 308537 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c532⟩, 1)] (by decide +kernel)

private theorem c684 : Nat.Prime 310559 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c10⟩, 1), (⟨_, c325⟩, 1)] (by decide +kernel)

private theorem c685 : Nat.Prime 320513 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 10), (⟨_, c64⟩, 1)] (by decide +kernel)

private theorem c686 : Nat.Prime 325877 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c54⟩, 1), (⟨_, c65⟩, 1)] (by decide +kernel)

private theorem c687 : Nat.Prime 327869 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c587⟩, 1)] (by decide +kernel)

private theorem c688 : Nat.Prime 332069 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c4⟩, 1), (⟨_, c375⟩, 1)] (by decide +kernel)

private theorem c689 : Nat.Prime 334619 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c635⟩, 1)] (by decide +kernel)

private theorem c690 : Nat.Prime 340079 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c8⟩, 1), (⟨_, c373⟩, 1)] (by decide +kernel)

private theorem c691 : Nat.Prime 344791 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c172⟩, 1)] (by decide +kernel)

private theorem c692 : Nat.Prime 346891 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c10⟩, 1), (⟨_, c71⟩, 1)] (by decide +kernel)

private theorem c693 : Nat.Prime 348433 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c6⟩, 1), (⟨_, c17⟩, 1)] (by decide +kernel)

private theorem c694 : Nat.Prime 349981 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c7⟩, 1), (⟨_, c62⟩, 1)] (by decide +kernel)

private theorem c695 : Nat.Prime 350767 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c5⟩, 1), (⟨_, c196⟩, 1)] (by decide +kernel)

private theorem c696 : Nat.Prime 360907 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c112⟩, 1)] (by decide +kernel)

private theorem c697 : Nat.Prime 368327 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c504⟩, 1)] (by decide +kernel)

private theorem c698 : Nat.Prime 378683 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c9⟩, 1), (⟨_, c361⟩, 1)] (by decide +kernel)

private theorem c699 : Nat.Prime 380377 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 4), (⟨_, c101⟩, 1)] (by decide +kernel)

private theorem c700 : Nat.Prime 385901 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 2), (⟨_, c6⟩, 1), (⟨_, c48⟩, 1)] (by decide +kernel)

private theorem c701 : Nat.Prime 392363 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c651⟩, 1)] (by decide +kernel)

private theorem c702 : Nat.Prime 427351 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c11⟩, 1)] (by decide +kernel)

private theorem c703 : Nat.Prime 434977 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c8⟩, 1), (⟨_, c44⟩, 1)] (by decide +kernel)

private theorem c704 : Nat.Prime 443341 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c131⟩, 1)] (by decide +kernel)

private theorem c705 : Nat.Prime 448159 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c29⟩, 1), (⟨_, c112⟩, 1)] (by decide +kernel)

private theorem c706 : Nat.Prime 448999 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c365⟩, 1)] (by decide +kernel)

private theorem c707 : Nat.Prime 450377 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c7⟩, 1), (⟨_, c269⟩, 1)] (by decide +kernel)

private theorem c708 : Nat.Prime 450451 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1)] (by decide +kernel)

private theorem c709 : Nat.Prime 452519 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c18⟩, 1), (⟨_, c62⟩, 1)] (by decide +kernel)

private theorem c710 : Nat.Prime 467491 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c452⟩, 1)] (by decide +kernel)

private theorem c711 : Nat.Prime 478063 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 4), (⟨_, c5⟩, 1), (⟨_, c48⟩, 1)] (by decide +kernel)

private theorem c712 : Nat.Prime 487013 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c28⟩, 1), (⟨_, c161⟩, 1)] (by decide +kernel)

private theorem c713 : Nat.Prime 505051 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)] (by decide +kernel)

private theorem c714 : Nat.Prime 510203 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c281⟩, 1)] (by decide +kernel)

private theorem c715 : Nat.Prime 511223 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c82⟩, 1), (⟨_, c100⟩, 1)] (by decide +kernel)

private theorem c716 : Nat.Prime 512821 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c11⟩, 1)] (by decide +kernel)

private theorem c717 : Nat.Prime 518741 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c11⟩, 1), (⟨_, c117⟩, 1)] (by decide +kernel)

private theorem c718 : Nat.Prime 536971 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c254⟩, 1)] (by decide +kernel)

private theorem c719 : Nat.Prime 540541 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1)] (by decide +kernel)

private theorem c720 : Nat.Prime 543901 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c3⟩, 2), (⟨_, c11⟩, 1)] (by decide +kernel)

private theorem c721 : Nat.Prime 544171 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c24⟩, 1)] (by decide +kernel)

private theorem c722 : Nat.Prime 545089 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c38⟩, 1)] (by decide +kernel)

private theorem c723 : Nat.Prime 555557 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c623⟩, 1)] (by decide +kernel)

private theorem c724 : Nat.Prime 564973 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c8⟩, 2), (⟨_, c23⟩, 1)] (by decide +kernel)

private theorem c725 : Nat.Prime 580183 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c597⟩, 1)] (by decide +kernel)

private theorem c726 : Nat.Prime 599681 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 7), (⟨_, c2⟩, 1), (⟨_, c143⟩, 1)] (by decide +kernel)

private theorem c727 : Nat.Prime 600983 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c680⟩, 1)] (by decide +kernel)

private theorem c728 : Nat.Prime 606059 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c681⟩, 1)] (by decide +kernel)

private theorem c729 : Nat.Prime 624769 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 7), (⟨_, c1⟩, 1), (⟨_, c208⟩, 1)] (by decide +kernel)

private theorem c730 : Nat.Prime 638717 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c5⟩, 1), (⟨_, c19⟩, 1), (⟨_, c39⟩, 1)] (by decide +kernel)

private theorem c731 : Nat.Prime 689929 :=
  checked_lucas _ 26 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c7⟩, 1), (⟨_, c23⟩, 1)] (by decide +kernel)

private theorem c732 : Nat.Prime 694919 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 3), (⟨_, c150⟩, 1)] (by decide +kernel)

private theorem c733 : Nat.Prime 702211 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c23⟩, 1), (⟨_, c55⟩, 1)] (by decide +kernel)

private theorem c734 : Nat.Prime 713927 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c56⟩, 1), (⟨_, c177⟩, 1)] (by decide +kernel)

private theorem c735 : Nat.Prime 723227 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c556⟩, 1)] (by decide +kernel)

private theorem c736 : Nat.Prime 724639 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c8⟩, 1), (⟨_, c16⟩, 1), (⟨_, c23⟩, 1)] (by decide +kernel)

private theorem c737 : Nat.Prime 726589 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c478⟩, 1)] (by decide +kernel)

private theorem c738 : Nat.Prime 728293 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c32⟩, 1), (⟨_, c82⟩, 1)] (by decide +kernel)

private theorem c739 : Nat.Prime 730283 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c558⟩, 1)] (by decide +kernel)

private theorem c740 : Nat.Prime 745343 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c28⟩, 1), (⟨_, c55⟩, 1)] (by decide +kernel)

private theorem c741 : Nat.Prime 749027 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c51⟩, 1), (⟨_, c200⟩, 1)] (by decide +kernel)

private theorem c742 : Nat.Prime 751879 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c539⟩, 1)] (by decide +kernel)

private theorem c743 : Nat.Prime 775193 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c4⟩, 1), (⟨_, c8⟩, 1), (⟨_, c73⟩, 1)] (by decide +kernel)

private theorem c744 : Nat.Prime 782329 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c11⟩, 1), (⟨_, c137⟩, 1)] (by decide +kernel)

private theorem c745 : Nat.Prime 794993 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c4⟩, 1), (⟨_, c315⟩, 1)] (by decide +kernel)

private theorem c746 : Nat.Prime 812183 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c565⟩, 1)] (by decide +kernel)

private theorem c747 : Nat.Prime 819431 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c586⟩, 1)] (by decide +kernel)

private theorem c748 : Nat.Prime 825827 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c27⟩, 1), (⟨_, c48⟩, 1)] (by decide +kernel)

private theorem c749 : Nat.Prime 828731 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c424⟩, 1)] (by decide +kernel)

private theorem c750 : Nat.Prime 855293 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c11⟩, 1), (⟨_, c347⟩, 1)] (by decide +kernel)

private theorem c751 : Nat.Prime 862417 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 2), (⟨_, c15⟩, 1), (⟨_, c29⟩, 1)] (by decide +kernel)

private theorem c752 : Nat.Prime 863983 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c368⟩, 1)] (by decide +kernel)

private theorem c753 : Nat.Prime 872383 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c482⟩, 1)] (by decide +kernel)

private theorem c754 : Nat.Prime 893023 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c27⟩, 2)] (by decide +kernel)

private theorem c755 : Nat.Prime 902971 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c21⟩, 1), (⟨_, c30⟩, 1)] (by decide +kernel)

private theorem c756 : Nat.Prime 909091 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)] (by decide +kernel)

private theorem c757 : Nat.Prime 912337 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c22⟩, 1), (⟨_, c49⟩, 1)] (by decide +kernel)

private theorem c758 : Nat.Prime 952381 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)] (by decide +kernel)

private theorem c759 : Nat.Prime 1020407 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c714⟩, 1)] (by decide +kernel)

private theorem c760 : Nat.Prime 1038953 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c17⟩, 1), (⟨_, c233⟩, 1)] (by decide +kernel)

private theorem c761 : Nat.Prime 1055251 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 3), (⟨_, c3⟩, 1), (⟨_, c18⟩, 1)] (by decide +kernel)

private theorem c762 : Nat.Prime 1075463 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c56⟩, 1), (⟨_, c227⟩, 1)] (by decide +kernel)

private theorem c763 : Nat.Prime 1146713 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c480⟩, 1)] (by decide +kernel)

private theorem c764 : Nat.Prime 1149427 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c570⟩, 1)] (by decide +kernel)

private theorem c765 : Nat.Prime 1162789 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c8⟩, 1), (⟨_, c73⟩, 1)] (by decide +kernel)

private theorem c766 : Nat.Prime 1190701 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 5), (⟨_, c2⟩, 2), (⟨_, c3⟩, 2)] (by decide +kernel)

private theorem c767 : Nat.Prime 1220239 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c16⟩, 1), (⟨_, c73⟩, 1)] (by decide +kernel)

private theorem c768 : Nat.Prime 1224739 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c573⟩, 1)] (by decide +kernel)

private theorem c769 : Nat.Prime 1233593 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c57⟩, 1), (⟨_, c98⟩, 1)] (by decide +kernel)

private theorem c770 : Nat.Prime 1282051 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c11⟩, 1)] (by decide +kernel)

private theorem c771 : Nat.Prime 1347113 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c5⟩, 1), (⟨_, c433⟩, 1)] (by decide +kernel)

private theorem c772 : Nat.Prime 1390681 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c302⟩, 1)] (by decide +kernel)

private theorem c773 : Nat.Prime 1394417 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c589⟩, 1)] (by decide +kernel)

private theorem c774 : Nat.Prime 1428571 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)] (by decide +kernel)

private theorem c775 : Nat.Prime 1437047 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c7⟩, 1), (⟨_, c267⟩, 1)] (by decide +kernel)

private theorem c776 : Nat.Prime 1441049 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c502⟩, 1)] (by decide +kernel)

private theorem c777 : Nat.Prime 1455827 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c17⟩, 1), (⟨_, c426⟩, 1)] (by decide +kernel)

private theorem c778 : Nat.Prime 1457201 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c2⟩, 2), (⟨_, c293⟩, 1)] (by decide +kernel)

private theorem c779 : Nat.Prime 1460567 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c739⟩, 1)] (by decide +kernel)

private theorem c780 : Nat.Prime 1525639 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c23⟩, 1), (⟨_, c263⟩, 1)] (by decide +kernel)

private theorem c781 : Nat.Prime 1538461 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c11⟩, 1)] (by decide +kernel)

private theorem c782 : Nat.Prime 1549319 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c10⟩, 1), (⟨_, c501⟩, 1)] (by decide +kernel)

private theorem c783 : Nat.Prime 1555633 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 3), (⟨_, c5⟩, 1), (⟨_, c58⟩, 1)] (by decide +kernel)

private theorem c784 : Nat.Prime 1587301 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)] (by decide +kernel)

private theorem c785 : Nat.Prime 1607987 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c16⟩, 1), (⟨_, c438⟩, 1)] (by decide +kernel)

private theorem c786 : Nat.Prime 1615511 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1), (⟨_, c6⟩, 2), (⟨_, c13⟩, 1)] (by decide +kernel)

private theorem c787 : Nat.Prime 1657463 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c749⟩, 1)] (by decide +kernel)

private theorem c788 : Nat.Prime 1686749 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c27⟩, 1), (⟨_, c97⟩, 1)] (by decide +kernel)

private theorem c789 : Nat.Prime 1695061 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c13⟩, 1), (⟨_, c20⟩, 1)] (by decide +kernel)

private theorem c790 : Nat.Prime 1740499 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c678⟩, 1)] (by decide +kernel)

private theorem c791 : Nat.Prime 1754387 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c122⟩, 1), (⟨_, c167⟩, 1)] (by decide +kernel)

private theorem c792 : Nat.Prime 1761169 :=
  checked_lucas _ 17 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c526⟩, 1)] (by decide +kernel)

private theorem c793 : Nat.Prime 1780873 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c580⟩, 1)] (by decide +kernel)

private theorem c794 : Nat.Prime 1785713 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c50⟩, 1), (⟨_, c88⟩, 1)] (by decide +kernel)

private theorem c795 : Nat.Prime 1835129 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c42⟩, 1), (⟨_, c169⟩, 1)] (by decide +kernel)

private theorem c796 : Nat.Prime 1851851 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)] (by decide +kernel)

private theorem c797 : Nat.Prime 1856297 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c5⟩, 2), (⟨_, c179⟩, 1)] (by decide +kernel)

private theorem c798 : Nat.Prime 1923079 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c685⟩, 1)] (by decide +kernel)

private theorem c799 : Nat.Prime 1958651 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c13⟩, 1), (⟨_, c140⟩, 1)] (by decide +kernel)

private theorem c800 : Nat.Prime 1994947 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c50⟩, 1), (⟨_, c183⟩, 1)] (by decide +kernel)

private theorem c801 : Nat.Prime 2027449 :=
  checked_lucas _ 17 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c9⟩, 1), (⟨_, c145⟩, 1)] (by decide +kernel)

private theorem c802 : Nat.Prime 2096071 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c28⟩, 1), (⟨_, c108⟩, 1)] (by decide +kernel)

private theorem c803 : Nat.Prime 2105269 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c12⟩, 1), (⟨_, c74⟩, 1)] (by decide +kernel)

private theorem c804 : Nat.Prime 2121569 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c38⟩, 1), (⟨_, c75⟩, 1)] (by decide +kernel)

private theorem c805 : Nat.Prime 2122333 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c14⟩, 1), (⟨_, c15⟩, 1), (⟨_, c19⟩, 1)] (by decide +kernel)

private theorem c806 : Nat.Prime 2133031 :=
  checked_lucas _ 15 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c24⟩, 1), (⟨_, c121⟩, 1)] (by decide +kernel)

private theorem c807 : Nat.Prime 2138813 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c5⟩, 1), (⟨_, c538⟩, 1)] (by decide +kernel)

private theorem c808 : Nat.Prime 2168711 :=
  checked_lucas _ 23 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c32⟩, 1), (⟨_, c202⟩, 1)] (by decide +kernel)

private theorem c809 : Nat.Prime 2222219 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c81⟩, 1), (⟨_, c252⟩, 1)] (by decide +kernel)

private theorem c810 : Nat.Prime 2264153 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c4⟩, 2), (⟨_, c246⟩, 1)] (by decide +kernel)

private theorem c811 : Nat.Prime 2307989 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c6⟩, 1), (⟨_, c519⟩, 1)] (by decide +kernel)

private theorem c812 : Nat.Prime 2380951 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)] (by decide +kernel)

private theorem c813 : Nat.Prime 2380957 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c653⟩, 1)] (by decide +kernel)

private theorem c814 : Nat.Prime 2499997 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c656⟩, 1)] (by decide +kernel)

private theorem c815 : Nat.Prime 2516603 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c20⟩, 1), (⟨_, c200⟩, 1)] (by decide +kernel)

private theorem c816 : Nat.Prime 2525099 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c29⟩, 1), (⟨_, c415⟩, 1)] (by decide +kernel)

private theorem c817 : Nat.Prime 2531981 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c114⟩, 1)] (by decide +kernel)

private theorem c818 : Nat.Prime 2613353 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c8⟩, 1), (⟨_, c230⟩, 1)] (by decide +kernel)

private theorem c819 : Nat.Prime 2623331 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c7⟩, 1), (⟨_, c440⟩, 1)] (by decide +kernel)

private theorem c820 : Nat.Prime 2633509 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c42⟩, 1), (⟨_, c73⟩, 1)] (by decide +kernel)

private theorem c821 : Nat.Prime 2750171 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c15⟩, 1), (⟨_, c330⟩, 1)] (by decide +kernel)

private theorem c822 : Nat.Prime 2796397 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c87⟩, 1), (⟨_, c91⟩, 1)] (by decide +kernel)

private theorem c823 : Nat.Prime 2807537 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c48⟩, 1), (⟨_, c128⟩, 1)] (by decide +kernel)

private theorem c824 : Nat.Prime 2864473 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c394⟩, 1)] (by decide +kernel)

private theorem c825 : Nat.Prime 2958707 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c77⟩, 1), (⟨_, c289⟩, 1)] (by decide +kernel)

private theorem c826 : Nat.Prime 2978267 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c13⟩, 1), (⟨_, c523⟩, 1)] (by decide +kernel)

private theorem c827 : Nat.Prime 3333331 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)] (by decide +kernel)

private theorem c828 : Nat.Prime 3373499 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c788⟩, 1)] (by decide +kernel)

private theorem c829 : Nat.Prime 3448273 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c7⟩, 2), (⟨_, c45⟩, 1)] (by decide +kernel)

private theorem c830 : Nat.Prime 3475543 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c22⟩, 1), (⟨_, c148⟩, 1)] (by decide +kernel)

private theorem c831 : Nat.Prime 3481099 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c725⟩, 1)] (by decide +kernel)

private theorem c832 : Nat.Prime 3489533 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c753⟩, 1)] (by decide +kernel)

private theorem c833 : Nat.Prime 3507671 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c695⟩, 1)] (by decide +kernel)

private theorem c834 : Nat.Prime 3535391 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c9⟩, 1), (⟨_, c20⟩, 1), (⟨_, c38⟩, 1)] (by decide +kernel)

private theorem c835 : Nat.Prime 3550301 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 2), (⟨_, c5⟩, 1), (⟨_, c260⟩, 1)] (by decide +kernel)

private theorem c836 : Nat.Prime 3571423 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c26⟩, 1), (⟨_, c347⟩, 1)] (by decide +kernel)

private theorem c837 : Nat.Prime 3571429 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c6⟩, 1), (⟨_, c12⟩, 1), (⟨_, c17⟩, 1)] (by decide +kernel)

private theorem c838 : Nat.Prime 3571433 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c21⟩, 1), (⟨_, c345⟩, 1)] (by decide +kernel)

private theorem c839 : Nat.Prime 3653509 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c682⟩, 1)] (by decide +kernel)

private theorem c840 : Nat.Prime 3655261 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c144⟩, 1)] (by decide +kernel)

private theorem c841 : Nat.Prime 3670259 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c795⟩, 1)] (by decide +kernel)

private theorem c842 : Nat.Prime 3832303 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c730⟩, 1)] (by decide +kernel)

private theorem c843 : Nat.Prime 3991139 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c22⟩, 1), (⟨_, c496⟩, 1)] (by decide +kernel)

private theorem c844 : Nat.Prime 4000957 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c9⟩, 1), (⟨_, c420⟩, 1)] (by decide +kernel)

private theorem c845 : Nat.Prime 4030613 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c8⟩, 1), (⟨_, c43⟩, 1), (⟨_, c48⟩, 1)] (by decide +kernel)

private theorem c846 : Nat.Prime 4111951 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c21⟩, 1), (⟨_, c68⟩, 1)] (by decide +kernel)

private theorem c847 : Nat.Prime 4162693 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c692⟩, 1)] (by decide +kernel)

private theorem c848 : Nat.Prime 4166671 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c623⟩, 1)] (by decide +kernel)

private theorem c849 : Nat.Prime 4189987 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c662⟩, 1)] (by decide +kernel)

private theorem c850 : Nat.Prime 4243139 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c804⟩, 1)] (by decide +kernel)

private theorem c851 : Nat.Prime 4317121 :=
  checked_lucas _ 22 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c196⟩, 1)] (by decide +kernel)

private theorem c852 : Nat.Prime 4545461 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c9⟩, 1), (⟨_, c85⟩, 1)] (by decide +kernel)

private theorem c853 : Nat.Prime 4611289 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c462⟩, 1)] (by decide +kernel)

private theorem c854 : Nat.Prime 4716869 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c5⟩, 1), (⟨_, c592⟩, 1)] (by decide +kernel)

private theorem c855 : Nat.Prime 4726597 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c561⟩, 1)] (by decide +kernel)

private theorem c856 : Nat.Prime 4816153 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 3), (⟨_, c4⟩, 1), (⟨_, c229⟩, 1)] (by decide +kernel)

private theorem c857 : Nat.Prime 4880957 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c767⟩, 1)] (by decide +kernel)

private theorem c858 : Nat.Prime 4999999 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c42⟩, 1), (⟨_, c313⟩, 1)] (by decide +kernel)

private theorem c859 : Nat.Prime 5181353 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c4⟩, 1), (⟨_, c24⟩, 1), (⟨_, c104⟩, 1)] (by decide +kernel)

private theorem c860 : Nat.Prime 5226707 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c818⟩, 1)] (by decide +kernel)

private theorem c861 : Nat.Prime 5246663 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c819⟩, 1)] (by decide +kernel)

private theorem c862 : Nat.Prime 5314691 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c27⟩, 1), (⟨_, c321⟩, 1)] (by decide +kernel)

private theorem c863 : Nat.Prime 5412217 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c660⟩, 1)] (by decide +kernel)

private theorem c864 : Nat.Prime 5555567 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c15⟩, 1), (⟨_, c272⟩, 1)] (by decide +kernel)

private theorem c865 : Nat.Prime 5638663 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c6⟩, 1), (⟨_, c468⟩, 1)] (by decide +kernel)

private theorem c866 : Nat.Prime 5892559 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c62⟩, 1), (⟨_, c84⟩, 1)] (by decide +kernel)

private theorem c867 : Nat.Prime 6071971 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c10⟩, 1), (⟨_, c361⟩, 1)] (by decide +kernel)

private theorem c868 : Nat.Prime 6541069 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c722⟩, 1)] (by decide +kernel)

private theorem c869 : Nat.Prime 6666679 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c616⟩, 1)] (by decide +kernel)

private theorem c870 : Nat.Prime 6740197 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c8⟩, 1), (⟨_, c497⟩, 1)] (by decide +kernel)

private theorem c871 : Nat.Prime 6818191 :=
  checked_lucas _ 12 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c9⟩, 1), (⟨_, c85⟩, 1)] (by decide +kernel)

private theorem c872 : Nat.Prime 7130051 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c626⟩, 1)] (by decide +kernel)

private theorem c873 : Nat.Prime 7142851 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c2⟩, 2), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)] (by decide +kernel)

private theorem c874 : Nat.Prime 7220867 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c99⟩, 1), (⟨_, c359⟩, 1)] (by decide +kernel)

private theorem c875 : Nat.Prime 8322283 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c6⟩, 1), (⟨_, c506⟩, 1)] (by decide +kernel)

private theorem c876 : Nat.Prime 8335771 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c677⟩, 1)] (by decide +kernel)

private theorem c877 : Nat.Prime 8465339 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 2), (⟨_, c588⟩, 1)] (by decide +kernel)

private theorem c878 : Nat.Prime 8958853 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c20⟩, 1), (⟨_, c89⟩, 1)] (by decide +kernel)

private theorem c879 : Nat.Prime 9090901 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1)] (by decide +kernel)

private theorem c880 : Nat.Prime 9090919 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c713⟩, 1)] (by decide +kernel)

private theorem c881 : Nat.Prime 9483499 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c8⟩, 1), (⟨_, c494⟩, 1)] (by decide +kernel)

private theorem c882 : Nat.Prime 10150801 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c4⟩, 1), (⟨_, c127⟩, 1)] (by decide +kernel)

private theorem c883 : Nat.Prime 10163353 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c20⟩, 1), (⟨_, c349⟩, 1)] (by decide +kernel)

private theorem c884 : Nat.Prime 10438873 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c8⟩, 1), (⟨_, c472⟩, 1)] (by decide +kernel)

private theorem c885 : Nat.Prime 10696097 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c36⟩, 1), (⟨_, c233⟩, 1)] (by decide +kernel)

private theorem c886 : Nat.Prime 10705169 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c10⟩, 1), (⟨_, c29⟩, 1), (⟨_, c42⟩, 1)] (by decide +kernel)

private theorem c887 : Nat.Prime 11111099 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c39⟩, 1), (⟨_, c220⟩, 1)] (by decide +kernel)

private theorem c888 : Nat.Prime 11111119 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c9⟩, 1), (⟨_, c570⟩, 1)] (by decide +kernel)

private theorem c889 : Nat.Prime 11111131 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c616⟩, 1)] (by decide +kernel)

private theorem c890 : Nat.Prime 11111141 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c723⟩, 1)] (by decide +kernel)

private theorem c891 : Nat.Prime 11127563 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c15⟩, 1), (⟨_, c29⟩, 1), (⟨_, c142⟩, 1)] (by decide +kernel)

private theorem c892 : Nat.Prime 11642177 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 6), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c227⟩, 1)] (by decide +kernel)

private theorem c893 : Nat.Prime 12113053 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c627⟩, 1)] (by decide +kernel)

private theorem c894 : Nat.Prime 12480931 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c217⟩, 1)] (by decide +kernel)

private theorem c895 : Nat.Prime 12863897 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c785⟩, 1)] (by decide +kernel)

private theorem c896 : Nat.Prime 13823729 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c752⟩, 1)] (by decide +kernel)

private theorem c897 : Nat.Prime 14247203 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c16⟩, 1), (⟨_, c613⟩, 1)] (by decide +kernel)

private theorem c898 : Nat.Prime 14285717 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c837⟩, 1)] (by decide +kernel)

private theorem c899 : Nat.Prime 14864887 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c748⟩, 1)] (by decide +kernel)

private theorem c900 : Nat.Prime 14876039 :=
  checked_lucas _ 31 [(⟨_, c0⟩, 1), (⟨_, c232⟩, 1), (⟨_, c290⟩, 1)] (by decide +kernel)

private theorem c901 : Nat.Prime 14980541 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c741⟩, 1)] (by decide +kernel)

private theorem c902 : Nat.Prime 15500011 :=
  checked_lucas _ 17 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c7⟩, 1), (⟨_, c19⟩, 1), (⟨_, c73⟩, 1)] (by decide +kernel)

private theorem c903 : Nat.Prime 16666669 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c631⟩, 1)] (by decide +kernel)

private theorem c904 : Nat.Prime 17186839 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c824⟩, 1)] (by decide +kernel)

private theorem c905 : Nat.Prime 17947883 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c44⟩, 1), (⟨_, c546⟩, 1)] (by decide +kernel)

private theorem c906 : Nat.Prime 18320629 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c10⟩, 1), (⟨_, c266⟩, 1)] (by decide +kernel)

private theorem c907 : Nat.Prime 18352981 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 4), (⟨_, c2⟩, 1), (⟨_, c419⟩, 1)] (by decide +kernel)

private theorem c908 : Nat.Prime 19524377 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c21⟩, 1), (⟨_, c514⟩, 1)] (by decide +kernel)

private theorem c909 : Nat.Prime 19949471 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c800⟩, 1)] (by decide +kernel)

private theorem c910 : Nat.Prime 20000003 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c756⟩, 1)] (by decide +kernel)

private theorem c911 : Nat.Prime 20000023 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c10⟩, 1), (⟨_, c449⟩, 1)] (by decide +kernel)

private theorem c912 : Nat.Prime 21410339 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c886⟩, 1)] (by decide +kernel)

private theorem c913 : Nat.Prime 21748123 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c4⟩, 1), (⟨_, c7⟩, 1), (⟨_, c12⟩, 1), (⟨_, c14⟩, 1)] (by decide +kernel)

private theorem c914 : Nat.Prime 22255127 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c891⟩, 1)] (by decide +kernel)

private theorem c915 : Nat.Prime 24064829 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c150⟩, 1), (⟨_, c352⟩, 1)] (by decide +kernel)

private theorem c916 : Nat.Prime 24671707 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c846⟩, 1)] (by decide +kernel)

private theorem c917 : Nat.Prime 25000009 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c59⟩, 1), (⟨_, c67⟩, 1)] (by decide +kernel)

private theorem c918 : Nat.Prime 25000033 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c671⟩, 1)] (by decide +kernel)

private theorem c919 : Nat.Prime 25344349 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c60⟩, 1), (⟨_, c81⟩, 1)] (by decide +kernel)

private theorem c920 : Nat.Prime 28015093 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c3⟩, 1), (⟨_, c527⟩, 1)] (by decide +kernel)

private theorem c921 : Nat.Prime 28571507 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c12⟩, 1), (⟨_, c693⟩, 1)] (by decide +kernel)

private theorem c922 : Nat.Prime 32142941 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c32⟩, 1), (⟨_, c422⟩, 1)] (by decide +kernel)

private theorem c923 : Nat.Prime 32857819 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c744⟩, 1)] (by decide +kernel)

private theorem c924 : Nat.Prime 32980081 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c18⟩, 1), (⟨_, c61⟩, 1)] (by decide +kernel)

private theorem c925 : Nat.Prime 33198437 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c203⟩, 1), (⟨_, c331⟩, 1)] (by decide +kernel)

private theorem c926 : Nat.Prime 33333319 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c796⟩, 1)] (by decide +kernel)

private theorem c927 : Nat.Prime 33333347 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c175⟩, 1), (⟨_, c430⟩, 1)] (by decide +kernel)

private theorem c928 : Nat.Prime 33333359 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c46⟩, 1), (⟨_, c583⟩, 1)] (by decide +kernel)

private theorem c929 : Nat.Prime 33333373 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c7⟩, 1), (⟨_, c549⟩, 1)] (by decide +kernel)

private theorem c930 : Nat.Prime 33333403 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c864⟩, 1)] (by decide +kernel)

private theorem c931 : Nat.Prime 33339629 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c766⟩, 1)] (by decide +kernel)

private theorem c932 : Nat.Prime 33914767 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c83⟩, 1), (⟨_, c429⟩, 1)] (by decide +kernel)

private theorem c933 : Nat.Prime 33916997 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c8⟩, 1), (⟨_, c39⟩, 1), (⟨_, c234⟩, 1)] (by decide +kernel)

private theorem c934 : Nat.Prime 39268297 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c22⟩, 1), (⟨_, c363⟩, 1)] (by decide +kernel)

private theorem c935 : Nat.Prime 41095913 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c525⟩, 1)] (by decide +kernel)

private theorem c936 : Nat.Prime 43325257 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c622⟩, 1)] (by decide +kernel)

private theorem c937 : Nat.Prime 47205349 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c7⟩, 1), (⟨_, c655⟩, 1)] (by decide +kernel)

private theorem c938 : Nat.Prime 47450099 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c28⟩, 1), (⟨_, c659⟩, 1)] (by decide +kernel)

private theorem c939 : Nat.Prime 48733973 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c790⟩, 1)] (by decide +kernel)

private theorem c940 : Nat.Prime 49032337 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c24⟩, 1), (⟨_, c409⟩, 1)] (by decide +kernel)

private theorem c941 : Nat.Prime 49999991 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c858⟩, 1)] (by decide +kernel)

private theorem c942 : Nat.Prime 50000021 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c7⟩, 1), (⟨_, c471⟩, 1)] (by decide +kernel)

private theorem c943 : Nat.Prime 50000059 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c7⟩, 1), (⟨_, c549⟩, 1)] (by decide +kernel)

private theorem c944 : Nat.Prime 50000063 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c838⟩, 1)] (by decide +kernel)

private theorem c945 : Nat.Prime 52034023 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c15⟩, 1), (⟨_, c466⟩, 1)] (by decide +kernel)

private theorem c946 : Nat.Prime 57939913 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c9⟩, 1), (⟨_, c507⟩, 1)] (by decide +kernel)

private theorem c947 : Nat.Prime 63380269 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c37⟩, 1), (⟨_, c199⟩, 1)] (by decide +kernel)

private theorem c948 : Nat.Prime 63878281 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c11⟩, 1), (⟨_, c443⟩, 1)] (by decide +kernel)

private theorem c949 : Nat.Prime 65410691 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c868⟩, 1)] (by decide +kernel)

private theorem c950 : Nat.Prime 65890843 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c9⟩, 1), (⟨_, c698⟩, 1)] (by decide +kernel)

private theorem c951 : Nat.Prime 66499931 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c13⟩, 1), (⟨_, c489⟩, 1)] (by decide +kernel)

private theorem c952 : Nat.Prime 75685999 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c9⟩, 1), (⟨_, c703⟩, 1)] (by decide +kernel)

private theorem c953 : Nat.Prime 78214177 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 2), (⟨_, c16⟩, 1), (⟨_, c316⟩, 1)] (by decide +kernel)

private theorem c954 : Nat.Prime 78321151 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c639⟩, 1)] (by decide +kernel)

private theorem c955 : Nat.Prime 79422227 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 2), (⟨_, c663⟩, 1)] (by decide +kernel)

private theorem c956 : Nat.Prime 80612261 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c845⟩, 1)] (by decide +kernel)

private theorem c957 : Nat.Prime 80659499 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c9⟩, 1), (⟨_, c772⟩, 1)] (by decide +kernel)

private theorem c958 : Nat.Prime 83439407 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c304⟩, 1), (⟨_, c410⟩, 1)] (by decide +kernel)

private theorem c959 : Nat.Prime 88111963 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 4), (⟨_, c720⟩, 1)] (by decide +kernel)

private theorem c960 : Nat.Prime 90940273 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c64⟩, 1), (⟨_, c355⟩, 1)] (by decide +kernel)

private theorem c961 : Nat.Prime 92727473 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c124⟩, 1), (⟨_, c379⟩, 1)] (by decide +kernel)

private theorem c962 : Nat.Prime 98686829 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c916⟩, 1)] (by decide +kernel)

private theorem c963 : Nat.Prime 99999931 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c827⟩, 1)] (by decide +kernel)

private theorem c964 : Nat.Prime 100000037 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c917⟩, 1)] (by decide +kernel)

private theorem c965 : Nat.Prime 100000127 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c944⟩, 1)] (by decide +kernel)

private theorem c966 : Nat.Prime 100000217 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c78⟩, 1), (⟨_, c512⟩, 1)] (by decide +kernel)

private theorem c967 : Nat.Prime 100000223 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c6⟩, 1), (⟨_, c23⟩, 1), (⟨_, c317⟩, 1)] (by decide +kernel)

private theorem c968 : Nat.Prime 101869057 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 9), (⟨_, c1⟩, 3), (⟨_, c372⟩, 1)] (by decide +kernel)

private theorem c969 : Nat.Prime 107143021 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c653⟩, 1)] (by decide +kernel)

private theorem c970 : Nat.Prime 114649607 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c11⟩, 1), (⟨_, c782⟩, 1)] (by decide +kernel)

private theorem c971 : Nat.Prime 120000007 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c758⟩, 1)] (by decide +kernel)

private theorem c972 : Nat.Prime 122092939 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c4⟩, 1), (⟨_, c20⟩, 1), (⟨_, c390⟩, 1)] (by decide +kernel)

private theorem c973 : Nat.Prime 124050587 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c865⟩, 1)] (by decide +kernel)

private theorem c974 : Nat.Prime 132999863 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c951⟩, 1)] (by decide +kernel)

private theorem c975 : Nat.Prime 139581877 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c12⟩, 1), (⟨_, c535⟩, 1)] (by decide +kernel)

private theorem c976 : Nat.Prime 141790937 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c817⟩, 1)] (by decide +kernel)

private theorem c977 : Nat.Prime 142857317 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c165⟩, 1), (⟨_, c312⟩, 1)] (by decide +kernel)

private theorem c978 : Nat.Prime 145932991 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c732⟩, 1)] (by decide +kernel)

private theorem c979 : Nat.Prime 165884749 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c896⟩, 1)] (by decide +kernel)

private theorem c980 : Nat.Prime 177522421 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c825⟩, 1)] (by decide +kernel)

private theorem c981 : Nat.Prime 189635441 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c2⟩, 1), (⟨_, c16⟩, 1), (⟨_, c534⟩, 1)] (by decide +kernel)

private theorem c982 : Nat.Prime 200000081 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c7⟩, 1), (⟨_, c471⟩, 1)] (by decide +kernel)

private theorem c983 : Nat.Prime 200000083 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c927⟩, 1)] (by decide +kernel)

private theorem c984 : Nat.Prime 200000237 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c943⟩, 1)] (by decide +kernel)

private theorem c985 : Nat.Prime 200000239 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c929⟩, 1)] (by decide +kernel)

private theorem c986 : Nat.Prime 203999951 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c4⟩, 2), (⟨_, c319⟩, 1)] (by decide +kernel)

private theorem c987 : Nat.Prime 208108337 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c98⟩, 1), (⟨_, c493⟩, 1)] (by decide +kernel)

private theorem c988 : Nat.Prime 208205801 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 2), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c7⟩, 1), (⟨_, c61⟩, 1)] (by decide +kernel)

private theorem c989 : Nat.Prime 216191299 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c58⟩, 1), (⟨_, c620⟩, 1)] (by decide +kernel)

private theorem c990 : Nat.Prime 220258037 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c15⟩, 1), (⟨_, c760⟩, 1)] (by decide +kernel)

private theorem c991 : Nat.Prime 255813713 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c3⟩, 2), (⟨_, c4⟩, 1), (⟨_, c510⟩, 1)] (by decide +kernel)

private theorem c992 : Nat.Prime 292857421 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c857⟩, 1)] (by decide +kernel)

private theorem c993 : Nat.Prime 323529457 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c870⟩, 1)] (by decide +kernel)

private theorem c994 : Nat.Prime 333430841 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 1), (⟨_, c876⟩, 1)] (by decide +kernel)

private theorem c995 : Nat.Prime 352324421 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c815⟩, 1)] (by decide +kernel)

private theorem c996 : Nat.Prime 354253111 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c16⟩, 1), (⟨_, c55⟩, 1), (⟨_, c126⟩, 1)] (by decide +kernel)

private theorem c997 : Nat.Prime 363761093 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c960⟩, 1)] (by decide +kernel)

private theorem c998 : Nat.Prime 400001099 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c921⟩, 1)] (by decide +kernel)

private theorem c999 : Nat.Prime 400001101 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c106⟩, 1), (⟨_, c236⟩, 1)] (by decide +kernel)

private theorem c1000 : Nat.Prime 400001111 :=
  checked_lucas _ 22 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c7⟩, 1), (⟨_, c803⟩, 1)] (by decide +kernel)

private theorem c1001 : Nat.Prime 400001113 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 3), (⟨_, c3⟩, 3), (⟨_, c337⟩, 1)] (by decide +kernel)

private theorem c1002 : Nat.Prime 436375837 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 4), (⟨_, c5⟩, 1), (⟨_, c64⟩, 1), (⟨_, c66⟩, 1)] (by decide +kernel)

private theorem c1003 : Nat.Prime 462500911 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c12⟩, 1), (⟨_, c617⟩, 1)] (by decide +kernel)

private theorem c1004 : Nat.Prime 469421767 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c4⟩, 1), (⟨_, c8⟩, 1), (⟨_, c600⟩, 1)] (by decide +kernel)

private theorem c1005 : Nat.Prime 469565053 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c26⟩, 1), (⟨_, c522⟩, 1)] (by decide +kernel)

private theorem c1006 : Nat.Prime 480195841 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 8), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c8⟩, 1), (⟨_, c338⟩, 1)] (by decide +kernel)

private theorem c1007 : Nat.Prime 481120639 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c854⟩, 1)] (by decide +kernel)

private theorem c1008 : Nat.Prime 500001179 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c216⟩, 1), (⟨_, c388⟩, 1)] (by decide +kernel)

private theorem c1009 : Nat.Prime 545083843 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c114⟩, 1), (⟨_, c621⟩, 1)] (by decide +kernel)

private theorem c1010 : Nat.Prime 587500981 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 2), (⟨_, c585⟩, 1)] (by decide +kernel)

private theorem c1011 : Nat.Prime 596518829 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c303⟩, 1), (⟨_, c529⟩, 1)] (by decide +kernel)

private theorem c1012 : Nat.Prime 600000017 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c712⟩, 1)] (by decide +kernel)

private theorem c1013 : Nat.Prime 600000019 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c109⟩, 1), (⟨_, c633⟩, 1)] (by decide +kernel)

private theorem c1014 : Nat.Prime 600000761 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 1), (⟨_, c152⟩, 1), (⟨_, c446⟩, 1)] (by decide +kernel)

private theorem c1015 : Nat.Prime 600000763 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c965⟩, 1)] (by decide +kernel)

private theorem c1016 : Nat.Prime 600000809 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c4⟩, 1), (⟨_, c871⟩, 1)] (by decide +kernel)

private theorem c1017 : Nat.Prime 600000811 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c7⟩, 1), (⟨_, c15⟩, 1), (⟨_, c476⟩, 1)] (by decide +kernel)

private theorem c1018 : Nat.Prime 600001607 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c41⟩, 1), (⟨_, c787⟩, 1)] (by decide +kernel)

private theorem c1019 : Nat.Prime 600001609 :=
  checked_lucas _ 29 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c7⟩, 1), (⟨_, c38⟩, 1), (⟨_, c383⟩, 1)] (by decide +kernel)

private theorem c1020 : Nat.Prime 648347197 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c22⟩, 1), (⟨_, c594⟩, 1)] (by decide +kernel)

private theorem c1021 : Nat.Prime 666861683 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c994⟩, 1)] (by decide +kernel)

private theorem c1022 : Nat.Prime 800000447 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c10⟩, 1), (⟨_, c12⟩, 1), (⟨_, c544⟩, 1)] (by decide +kernel)

private theorem c1023 : Nat.Prime 800000449 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c685⟩, 1)] (by decide +kernel)

private theorem c1024 : Nat.Prime 831646261 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c23⟩, 1), (⟨_, c557⟩, 1)] (by decide +kernel)

private theorem c1025 : Nat.Prime 888026333 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c7⟩, 1), (⟨_, c192⟩, 1), (⟨_, c383⟩, 1)] (by decide +kernel)

private theorem c1026 : Nat.Prime 1000000409 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c4⟩, 1), (⟨_, c282⟩, 2)] (by decide +kernel)

private theorem c1027 : Nat.Prime 1000000411 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c927⟩, 1)] (by decide +kernel)

private theorem c1028 : Nat.Prime 1000001789 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c254⟩, 1), (⟨_, c598⟩, 1)] (by decide +kernel)

private theorem c1029 : Nat.Prime 1000001791 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c889⟩, 1)] (by decide +kernel)

private theorem c1030 : Nat.Prime 1000002359 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c1008⟩, 1)] (by decide +kernel)

private theorem c1031 : Nat.Prime 1000002361 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c9⟩, 1), (⟨_, c536⟩, 1)] (by decide +kernel)

private theorem c1032 : Nat.Prime 1107142381 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c72⟩, 1), (⟨_, c455⟩, 1)] (by decide +kernel)

private theorem c1033 : Nat.Prime 1182165641 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 1), (⟨_, c23⟩, 1), (⟨_, c688⟩, 1)] (by decide +kernel)

private theorem c1034 : Nat.Prime 1198797011 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c17⟩, 1), (⟨_, c40⟩, 1), (⟨_, c412⟩, 1)] (by decide +kernel)

private theorem c1035 : Nat.Prime 1200000071 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c971⟩, 1)] (by decide +kernel)

private theorem c1036 : Nat.Prime 1200000073 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c90⟩, 1), (⟨_, c599⟩, 1)] (by decide +kernel)

private theorem c1037 : Nat.Prime 1200001091 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c15⟩, 1), (⟨_, c810⟩, 1)] (by decide +kernel)

private theorem c1038 : Nat.Prime 1200001093 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c9⟩, 1), (⟨_, c77⟩, 1), (⟨_, c389⟩, 1)] (by decide +kernel)

private theorem c1039 : Nat.Prime 1200001739 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 2), (⟨_, c835⟩, 1)] (by decide +kernel)

private theorem c1040 : Nat.Prime 1200001741 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c20⟩, 1), (⟨_, c533⟩, 1)] (by decide +kernel)

private theorem c1041 : Nat.Prime 1200002231 :=
  checked_lucas _ 21 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c8⟩, 1), (⟨_, c740⟩, 1)] (by decide +kernel)

private theorem c1042 : Nat.Prime 1200002233 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c65⟩, 1), (⟨_, c160⟩, 1)] (by decide +kernel)

private theorem c1043 : Nat.Prime 1320001201 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c3⟩, 3), (⟨_, c156⟩, 1)] (by decide +kernel)

private theorem c1044 : Nat.Prime 1400002421 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c15⟩, 1), (⟨_, c41⟩, 1), (⟨_, c370⟩, 1)] (by decide +kernel)

private theorem c1045 : Nat.Prime 1400002423 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c5⟩, 2), (⟨_, c7⟩, 1), (⟨_, c192⟩, 1)] (by decide +kernel)

private theorem c1046 : Nat.Prime 1600000319 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c12⟩, 1), (⟨_, c27⟩, 1), (⟨_, c28⟩, 1), (⟨_, c51⟩, 1)] (by decide +kernel)

private theorem c1047 : Nat.Prime 1600000321 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c14⟩, 1), (⟨_, c524⟩, 1)] (by decide +kernel)

private theorem c1048 : Nat.Prime 1600000511 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c44⟩, 1), (⟨_, c746⟩, 1)] (by decide +kernel)

private theorem c1049 : Nat.Prime 1600000513 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 9), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c59⟩, 1), (⟨_, c67⟩, 1)] (by decide +kernel)

private theorem c1050 : Nat.Prime 1714288097 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c10⟩, 1), (⟨_, c23⟩, 1), (⟨_, c474⟩, 1)] (by decide +kernel)

private theorem c1051 : Nat.Prime 1734865313 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c74⟩, 1), (⟨_, c624⟩, 1)] (by decide +kernel)

private theorem c1052 : Nat.Prime 1762498537 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c24⟩, 1), (⟨_, c82⟩, 1), (⟨_, c213⟩, 1)] (by decide +kernel)

private theorem c1053 : Nat.Prime 1800004697 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c922⟩, 1)] (by decide +kernel)

private theorem c1054 : Nat.Prime 1800004699 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c132⟩, 1), (⟨_, c614⟩, 1)] (by decide +kernel)

private theorem c1055 : Nat.Prime 1800004859 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c268⟩, 1), (⟨_, c683⟩, 1)] (by decide +kernel)

private theorem c1056 : Nat.Prime 1800004861 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c11⟩, 1), (⟨_, c673⟩, 1)] (by decide +kernel)

private theorem c1057 : Nat.Prime 2000000279 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c10⟩, 1), (⟨_, c19⟩, 1), (⟨_, c51⟩, 1), (⟨_, c221⟩, 1)] (by decide +kernel)

private theorem c1058 : Nat.Prime 2000002259 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c43⟩, 1), (⟨_, c859⟩, 1)] (by decide +kernel)

private theorem c1059 : Nat.Prime 2000002261 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c8⟩, 1), (⟨_, c18⟩, 1), (⟨_, c24⟩, 1), (⟨_, c47⟩, 1)] (by decide +kernel)

private theorem c1060 : Nat.Prime 2000002439 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c977⟩, 1)] (by decide +kernel)

private theorem c1061 : Nat.Prime 2000002441 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c11⟩, 1), (⟨_, c708⟩, 1)] (by decide +kernel)

private theorem c1062 : Nat.Prime 2000002619 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c107⟩, 1), (⟨_, c786⟩, 1)] (by decide +kernel)

private theorem c1063 : Nat.Prime 2000003699 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 2), (⟨_, c4⟩, 1), (⟨_, c11⟩, 1), (⟨_, c12⟩, 1), (⟨_, c170⟩, 1)] (by decide +kernel)

private theorem c1064 : Nat.Prime 2000003701 :=
  checked_lucas _ 18 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c869⟩, 1)] (by decide +kernel)

private theorem c1065 : Nat.Prime 2050000717 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c24⟩, 1), (⟨_, c792⟩, 1)] (by decide +kernel)

private theorem c1066 : Nat.Prime 2154542869 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c909⟩, 1)] (by decide +kernel)

private theorem c1067 : Nat.Prime 2200000967 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c495⟩, 1), (⟨_, c547⟩, 1)] (by decide +kernel)

private theorem c1068 : Nat.Prime 2200000969 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c4⟩, 1), (⟨_, c8⟩, 2), (⟨_, c16⟩, 1), (⟨_, c23⟩, 1)] (by decide +kernel)

private theorem c1069 : Nat.Prime 2200003277 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c11⟩, 1), (⟨_, c899⟩, 1)] (by decide +kernel)

private theorem c1070 : Nat.Prime 2200003279 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c9⟩, 1), (⟨_, c764⟩, 1)] (by decide +kernel)

private theorem c1071 : Nat.Prime 2344767889 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c28⟩, 1), (⟨_, c705⟩, 1)] (by decide +kernel)

private theorem c1072 : Nat.Prime 2364331283 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1033⟩, 1)] (by decide +kernel)

private theorem c1073 : Nat.Prime 2392926113 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c377⟩, 1), (⟨_, c401⟩, 1)] (by decide +kernel)

private theorem c1074 : Nat.Prime 2400001727 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c491⟩, 1), (⟨_, c559⟩, 1)] (by decide +kernel)

private theorem c1075 : Nat.Prime 2400001729 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c20⟩, 1), (⟨_, c637⟩, 1)] (by decide +kernel)

private theorem c1076 : Nat.Prime 2400003887 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c7⟩, 1), (⟨_, c17⟩, 1), (⟨_, c46⟩, 1), (⟨_, c117⟩, 1)] (by decide +kernel)

private theorem c1077 : Nat.Prime 2400003889 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c16⟩, 1), (⟨_, c82⟩, 1), (⟨_, c222⟩, 1)] (by decide +kernel)

private theorem c1078 : Nat.Prime 2446262477 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 2), (⟨_, c894⟩, 1)] (by decide +kernel)

private theorem c1079 : Nat.Prime 2620727537 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c3⟩, 1), (⟨_, c13⟩, 1), (⟨_, c721⟩, 1)] (by decide +kernel)

private theorem c1080 : Nat.Prime 2669853479 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c8⟩, 3), (⟨_, c606⟩, 1)] (by decide +kernel)

private theorem c1081 : Nat.Prime 2747249023 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c949⟩, 1)] (by decide +kernel)

private theorem c1082 : Nat.Prime 2799999971 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c198⟩, 1), (⟨_, c644⟩, 1)] (by decide +kernel)

private theorem c1083 : Nat.Prime 2799999973 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c20⟩, 1), (⟨_, c25⟩, 1), (⟨_, c32⟩, 1)] (by decide +kernel)

private theorem c1084 : Nat.Prime 2800000811 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c70⟩, 1), (⟨_, c543⟩, 1)] (by decide +kernel)

private theorem c1085 : Nat.Prime 2800000813 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c15⟩, 1), (⟨_, c31⟩, 1), (⟨_, c318⟩, 1)] (by decide +kernel)

private theorem c1086 : Nat.Prime 2800004171 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c22⟩, 1), (⟨_, c828⟩, 1)] (by decide +kernel)

private theorem c1087 : Nat.Prime 2800004173 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c9⟩, 1), (⟨_, c764⟩, 1)] (by decide +kernel)

private theorem c1088 : Nat.Prime 2800006019 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c17⟩, 1), (⟨_, c45⟩, 1), (⟨_, c610⟩, 1)] (by decide +kernel)

private theorem c1089 : Nat.Prime 2800006021 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 2), (⟨_, c94⟩, 1), (⟨_, c104⟩, 1)] (by decide +kernel)

private theorem c1090 : Nat.Prime 3000003959 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c22⟩, 1), (⟨_, c81⟩, 1), (⟨_, c351⟩, 1)] (by decide +kernel)

private theorem c1091 : Nat.Prime 3000003961 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c918⟩, 1)] (by decide +kernel)

private theorem c1092 : Nat.Prime 3000004589 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c969⟩, 1)] (by decide +kernel)

private theorem c1093 : Nat.Prime 3000004619 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c21⟩, 1), (⟨_, c779⟩, 1)] (by decide +kernel)

private theorem c1094 : Nat.Prime 3000004621 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c7⟩, 1), (⟨_, c632⟩, 1)] (by decide +kernel)

private theorem c1095 : Nat.Prime 3000007499 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c301⟩, 1), (⟨_, c701⟩, 1)] (by decide +kernel)

private theorem c1096 : Nat.Prime 3000007501 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 4), (⟨_, c3⟩, 1), (⟨_, c563⟩, 1)] (by decide +kernel)

private theorem c1097 : Nat.Prime 3000007739 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c235⟩, 1), (⟨_, c378⟩, 1)] (by decide +kernel)

private theorem c1098 : Nat.Prime 3000007741 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c121⟩, 1), (⟨_, c574⟩, 1)] (by decide +kernel)

private theorem c1099 : Nat.Prime 3249999967 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c201⟩, 1), (⟨_, c691⟩, 1)] (by decide +kernel)

private theorem c1100 : Nat.Prime 3473649889 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c8⟩, 1), (⟨_, c12⟩, 1), (⟨_, c531⟩, 1)] (by decide +kernel)

private theorem c1101 : Nat.Prime 3480000661 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c30⟩, 1), (⟨_, c630⟩, 1)] (by decide +kernel)

private theorem c1102 : Nat.Prime 3600000539 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c141⟩, 1), (⟨_, c799⟩, 1)] (by decide +kernel)

private theorem c1103 : Nat.Prime 3600000541 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c910⟩, 1)] (by decide +kernel)

private theorem c1104 : Nat.Prime 3600001439 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 2), (⟨_, c900⟩, 1)] (by decide +kernel)

private theorem c1105 : Nat.Prime 3600001441 :=
  checked_lucas _ 29 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c7⟩, 1), (⟨_, c471⟩, 1)] (by decide +kernel)

private theorem c1106 : Nat.Prime 3600007379 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c12⟩, 1), (⟨_, c843⟩, 1)] (by decide +kernel)

private theorem c1107 : Nat.Prime 3600007381 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c8⟩, 1), (⟨_, c554⟩, 1)] (by decide +kernel)

private theorem c1108 : Nat.Prime 3600007559 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 2), (⟨_, c7⟩, 1), (⟨_, c13⟩, 1), (⟨_, c545⟩, 1)] (by decide +kernel)

private theorem c1109 : Nat.Prime 3600007561 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c24⟩, 1), (⟨_, c601⟩, 1)] (by decide +kernel)

private theorem c1110 : Nat.Prime 3800002697 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c306⟩, 1), (⟨_, c459⟩, 1)] (by decide +kernel)

private theorem c1111 : Nat.Prime 3800002699 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c7⟩, 1), (⟨_, c888⟩, 1)] (by decide +kernel)

private theorem c1112 : Nat.Prime 4000000559 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1057⟩, 1)] (by decide +kernel)

private theorem c1113 : Nat.Prime 4000000561 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c903⟩, 1)] (by decide +kernel)

private theorem c1114 : Nat.Prime 4000005239 :=
  checked_lucas _ 17 [(⟨_, c0⟩, 1), (⟨_, c1062⟩, 1)] (by decide +kernel)

private theorem c1115 : Nat.Prime 4000009199 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c351⟩, 1), (⟨_, c690⟩, 1)] (by decide +kernel)

private theorem c1116 : Nat.Prime 4000009201 :=
  checked_lucas _ 31 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c4⟩, 1), (⟨_, c7⟩, 1), (⟨_, c12⟩, 1), (⟨_, c74⟩, 1)] (by decide +kernel)

private theorem c1117 : Nat.Prime 4200008609 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c255⟩, 1), (⟨_, c550⟩, 1)] (by decide +kernel)

private theorem c1118 : Nat.Prime 4200008611 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c6⟩, 1), (⟨_, c8⟩, 1), (⟨_, c554⟩, 1)] (by decide +kernel)

private theorem c1119 : Nat.Prime 4300004213 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 2), (⟨_, c202⟩, 1), (⟨_, c441⟩, 1)] (by decide +kernel)

private theorem c1120 : Nat.Prime 4400008271 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c24⟩, 1), (⟨_, c97⟩, 1), (⟨_, c164⟩, 1)] (by decide +kernel)

private theorem c1121 : Nat.Prime 4400008273 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 2), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c15⟩, 1), (⟨_, c272⟩, 1)] (by decide +kernel)

private theorem c1122 : Nat.Prime 4600002713 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c15⟩, 1), (⟨_, c230⟩, 1), (⟨_, c334⟩, 1)] (by decide +kernel)

private theorem c1123 : Nat.Prime 4750008217 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c892⟩, 1)] (by decide +kernel)

private theorem c1124 : Nat.Prime 4800002591 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c49⟩, 1), (⟨_, c802⟩, 1)] (by decide +kernel)

private theorem c1125 : Nat.Prime 4800002593 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c30⟩, 1), (⟨_, c328⟩, 1)] (by decide +kernel)

private theorem c1126 : Nat.Prime 4800004799 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c31⟩, 1), (⟨_, c906⟩, 1)] (by decide +kernel)

private theorem c1127 : Nat.Prime 4800004801 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c25⟩, 1), (⟨_, c402⟩, 1)] (by decide +kernel)

private theorem c1128 : Nat.Prime 4999999799 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c344⟩, 1), (⟨_, c704⟩, 1)] (by decide +kernel)

private theorem c1129 : Nat.Prime 4999999801 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c209⟩, 1), (⟨_, c323⟩, 1)] (by decide +kernel)

private theorem c1130 : Nat.Prime 5000006699 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c479⟩, 1), (⟨_, c615⟩, 1)] (by decide +kernel)

private theorem c1131 : Nat.Prime 5000006701 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c5⟩, 1), (⟨_, c702⟩, 1)] (by decide +kernel)

private theorem c1132 : Nat.Prime 5000013449 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c283⟩, 1), (⟨_, c643⟩, 1)] (by decide +kernel)

private theorem c1133 : Nat.Prime 5000013451 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c890⟩, 1)] (by decide +kernel)

private theorem c1134 : Nat.Prime 5200002131 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c119⟩, 1), (⟨_, c735⟩, 1)] (by decide +kernel)

private theorem c1135 : Nat.Prime 5200002133 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c927⟩, 1)] (by decide +kernel)

private theorem c1136 : Nat.Prime 5269969339 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c46⟩, 1), (⟨_, c847⟩, 1)] (by decide +kernel)

private theorem c1137 : Nat.Prime 5400002591 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c127⟩, 1), (⟨_, c733⟩, 1)] (by decide +kernel)

private theorem c1138 : Nat.Prime 5400002593 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 3), (⟨_, c10⟩, 1), (⟨_, c11⟩, 1), (⟨_, c340⟩, 1)] (by decide +kernel)

private theorem c1139 : Nat.Prime 5400009449 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c142⟩, 1), (⟨_, c737⟩, 1)] (by decide +kernel)

private theorem c1140 : Nat.Prime 5400009451 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c2⟩, 2), (⟨_, c4⟩, 1), (⟨_, c21⟩, 1), (⟨_, c316⟩, 1)] (by decide +kernel)

private theorem c1141 : Nat.Prime 5400011987 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c56⟩, 2), (⟨_, c528⟩, 1)] (by decide +kernel)

private theorem c1142 : Nat.Prime 5400011989 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c3⟩, 1), (⟨_, c6⟩, 1), (⟨_, c23⟩, 1), (⟨_, c317⟩, 1)] (by decide +kernel)

private theorem c1143 : Nat.Prime 5519993707 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c115⟩, 1), (⟨_, c706⟩, 1)] (by decide +kernel)

private theorem c1144 : Nat.Prime 6000003299 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c20⟩, 1), (⟨_, c935⟩, 1)] (by decide +kernel)

private theorem c1145 : Nat.Prime 6000003301 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c39⟩, 1), (⟨_, c43⟩, 1), (⟨_, c103⟩, 1)] (by decide +kernel)

private theorem c1146 : Nat.Prime 6000007439 :=
  checked_lucas _ 19 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c251⟩, 1), (⟨_, c577⟩, 1)] (by decide +kernel)

private theorem c1147 : Nat.Prime 6000007441 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c838⟩, 1)] (by decide +kernel)

private theorem c1148 : Nat.Prime 6000008279 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c336⟩, 1), (⟨_, c553⟩, 1)] (by decide +kernel)

private theorem c1149 : Nat.Prime 6000008281 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c116⟩, 1), (⟨_, c408⟩, 1)] (by decide +kernel)

private theorem c1150 : Nat.Prime 6000009179 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1092⟩, 1)] (by decide +kernel)

private theorem c1151 : Nat.Prime 6000009181 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c249⟩, 1), (⟨_, c295⟩, 1)] (by decide +kernel)

private theorem c1152 : Nat.Prime 6000012059 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c20⟩, 1), (⟨_, c44⟩, 1), (⟨_, c657⟩, 1)] (by decide +kernel)

private theorem c1153 : Nat.Prime 6000012061 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c25⟩, 1), (⟨_, c625⟩, 1)] (by decide +kernel)

private theorem c1154 : Nat.Prime 6200004401 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c2⟩, 2), (⟨_, c902⟩, 1)] (by decide +kernel)

private theorem c1155 : Nat.Prime 6200004403 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c10⟩, 1), (⟨_, c888⟩, 1)] (by decide +kernel)

private theorem c1156 : Nat.Prime 6219350647 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c11⟩, 1), (⟨_, c920⟩, 1)] (by decide +kernel)

private theorem c1157 : Nat.Prime 6600000791 :=
  checked_lucas _ 23 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c356⟩, 1), (⟨_, c605⟩, 1)] (by decide +kernel)

private theorem c1158 : Nat.Prime 6600000793 :=
  checked_lucas _ 15 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c837⟩, 1)] (by decide +kernel)

private theorem c1159 : Nat.Prime 6600002441 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 1), (⟨_, c375⟩, 1), (⟨_, c488⟩, 1)] (by decide +kernel)

private theorem c1160 : Nat.Prime 6600002443 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c964⟩, 1)] (by decide +kernel)

private theorem c1161 : Nat.Prime 6600004421 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c49⟩, 1), (⟨_, c776⟩, 1)] (by decide +kernel)

private theorem c1162 : Nat.Prime 6600004423 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c8⟩, 1), (⟨_, c14⟩, 1), (⟨_, c593⟩, 1)] (by decide +kernel)

private theorem c1163 : Nat.Prime 6600017027 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c8⟩, 1), (⟨_, c9⟩, 1), (⟨_, c30⟩, 1), (⟨_, c37⟩, 1), (⟨_, c51⟩, 1)] (by decide +kernel)

private theorem c1164 : Nat.Prime 6600017029 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c121⟩, 1), (⟨_, c574⟩, 1)] (by decide +kernel)

private theorem c1165 : Nat.Prime 6800008091 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c102⟩, 1), (⟨_, c763⟩, 1)] (by decide +kernel)

private theorem c1166 : Nat.Prime 6800008093 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c929⟩, 1)] (by decide +kernel)

private theorem c1167 : Nat.Prime 7200001079 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c1102⟩, 1)] (by decide +kernel)

private theorem c1168 : Nat.Prime 7200013607 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c178⟩, 1), (⟨_, c820⟩, 1)] (by decide +kernel)

private theorem c1169 : Nat.Prime 7200013609 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c12⟩, 1), (⟨_, c80⟩, 1), (⟨_, c346⟩, 1)] (by decide +kernel)

private theorem c1170 : Nat.Prime 7400012579 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c16⟩, 1), (⟨_, c878⟩, 1)] (by decide +kernel)

private theorem c1171 : Nat.Prime 7400014577 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c1003⟩, 1)] (by decide +kernel)

private theorem c1172 : Nat.Prime 7400014579 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c4⟩, 1), (⟨_, c11⟩, 1), (⟨_, c28⟩, 1), (⟨_, c273⟩, 1)] (by decide +kernel)

private theorem c1173 : Nat.Prime 7600008131 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c862⟩, 1)] (by decide +kernel)

private theorem c1174 : Nat.Prime 7600008133 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c7⟩, 1), (⟨_, c12⟩, 1), (⟨_, c674⟩, 1)] (by decide +kernel)

private theorem c1175 : Nat.Prime 7685604317 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c5⟩, 1), (⟨_, c73⟩, 1), (⟨_, c700⟩, 1)] (by decide +kernel)

private theorem c1176 : Nat.Prime 7719971899 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c952⟩, 1)] (by decide +kernel)

private theorem c1177 : Nat.Prime 7800010763 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c406⟩, 1), (⟨_, c699⟩, 1)] (by decide +kernel)

private theorem c1178 : Nat.Prime 7900001579 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 2), (⟨_, c956⟩, 1)] (by decide +kernel)

private theorem c1179 : Nat.Prime 8000005919 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c17⟩, 1), (⟨_, c47⟩, 1), (⟨_, c679⟩, 1)] (by decide +kernel)

private theorem c1180 : Nat.Prime 8000005921 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c46⟩, 1), (⟨_, c583⟩, 1)] (by decide +kernel)

private theorem c1181 : Nat.Prime 8000010479 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c1114⟩, 1)] (by decide +kernel)

private theorem c1182 : Nat.Prime 8000010481 :=
  checked_lucas _ 23 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 2), (⟨_, c4⟩, 1), (⟨_, c569⟩, 1)] (by decide +kernel)

private theorem c1183 : Nat.Prime 8000020799 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c20⟩, 1), (⟨_, c81⟩, 1), (⟨_, c207⟩, 1)] (by decide +kernel)

private theorem c1184 : Nat.Prime 8000020801 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c723⟩, 1)] (by decide +kernel)

private theorem c1185 : Nat.Prime 8200002869 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1065⟩, 1)] (by decide +kernel)

private theorem c1186 : Nat.Prime 8200002871 :=
  checked_lucas _ 15 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c12⟩, 1), (⟨_, c541⟩, 1)] (by decide +kernel)

private theorem c1187 : Nat.Prime 8200007789 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c992⟩, 1)] (by decide +kernel)

private theorem c1188 : Nat.Prime 8200010249 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c6⟩, 1), (⟨_, c226⟩, 1), (⟨_, c513⟩, 1)] (by decide +kernel)

private theorem c1189 : Nat.Prime 8200010251 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 3), (⟨_, c12⟩, 1), (⟨_, c26⟩, 1), (⟨_, c136⟩, 1)] (by decide +kernel)

private theorem c1190 : Nat.Prime 8400009071 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c12⟩, 1), (⟨_, c270⟩, 1), (⟨_, c366⟩, 1)] (by decide +kernel)

private theorem c1191 : Nat.Prime 8400009073 :=
  checked_lucas _ 19 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c798⟩, 1)] (by decide +kernel)

private theorem c1192 : Nat.Prime 8600008427 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1119⟩, 1)] (by decide +kernel)

private theorem c1193 : Nat.Prime 8600008429 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c4⟩, 1), (⟨_, c13⟩, 1), (⟨_, c713⟩, 1)] (by decide +kernel)

private theorem c1194 : Nat.Prime 8600010491 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c53⟩, 1), (⟨_, c654⟩, 1)] (by decide +kernel)

private theorem c1195 : Nat.Prime 8600010493 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c11⟩, 1), (⟨_, c13⟩, 1), (⟨_, c708⟩, 1)] (by decide +kernel)

private theorem c1196 : Nat.Prime 8750009887 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c13⟩, 1), (⟨_, c932⟩, 1)] (by decide +kernel)

private theorem c1197 : Nat.Prime 8800006511 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c37⟩, 1), (⟨_, c214⟩, 1), (⟨_, c276⟩, 1)] (by decide +kernel)

private theorem c1198 : Nat.Prime 8800006513 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c46⟩, 1), (⟨_, c583⟩, 1)] (by decide +kernel)

private theorem c1199 : Nat.Prime 8999998199 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c19⟩, 1), (⟨_, c947⟩, 1)] (by decide +kernel)

private theorem c1200 : Nat.Prime 8999998201 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c858⟩, 1)] (by decide +kernel)

private theorem c1201 : Nat.Prime 9000014039 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c397⟩, 1), (⟨_, c711⟩, 1)] (by decide +kernel)

private theorem c1202 : Nat.Prime 9000014041 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c124⟩, 1), (⟨_, c518⟩, 1)] (by decide +kernel)

private theorem c1203 : Nat.Prime 9200005427 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1122⟩, 1)] (by decide +kernel)

private theorem c1204 : Nat.Prime 9200005429 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c7⟩, 1), (⟨_, c8⟩, 1), (⟨_, c791⟩, 1)] (by decide +kernel)

private theorem c1205 : Nat.Prime 9400015697 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c1010⟩, 1)] (by decide +kernel)

private theorem c1206 : Nat.Prime 9400015699 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c14⟩, 1), (⟨_, c17⟩, 1), (⟨_, c27⟩, 1), (⟨_, c327⟩, 1)] (by decide +kernel)

private theorem c1207 : Nat.Prime 9599995679 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c139⟩, 1), (⟨_, c568⟩, 1)] (by decide +kernel)

private theorem c1208 : Nat.Prime 9599995681 :=
  checked_lucas _ 17 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c10⟩, 1), (⟨_, c23⟩, 1), (⟨_, c111⟩, 1)] (by decide +kernel)

private theorem c1209 : Nat.Prime 9600018719 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c12⟩, 1), (⟨_, c196⟩, 1), (⟨_, c582⟩, 1)] (by decide +kernel)

private theorem c1210 : Nat.Prime 9600018721 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c68⟩, 1), (⟨_, c564⟩, 1)] (by decide +kernel)

private theorem c1211 : Nat.Prime 9750009457 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 2), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c30⟩, 1), (⟨_, c262⟩, 1)] (by decide +kernel)

private theorem c1212 : Nat.Prime 9799999901 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 2), (⟨_, c42⟩, 1), (⟨_, c52⟩, 1), (⟨_, c233⟩, 1)] (by decide +kernel)

private theorem c1213 : Nat.Prime 9799999903 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c3⟩, 2), (⟨_, c4⟩, 1), (⟨_, c20⟩, 1), (⟨_, c25⟩, 1), (⟨_, c32⟩, 1)] (by decide +kernel)

private theorem c1214 : Nat.Prime 9800018717 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c10⟩, 1), (⟨_, c13⟩, 1), (⟨_, c113⟩, 1), (⟨_, c260⟩, 1)] (by decide +kernel)

private theorem c1215 : Nat.Prime 9800018719 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c297⟩, 1), (⟨_, c393⟩, 1)] (by decide +kernel)

private theorem c1216 : Nat.Prime 9800020187 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c18⟩, 1), (⟨_, c168⟩, 1), (⟨_, c343⟩, 1)] (by decide +kernel)

private theorem c1217 : Nat.Prime 9800020189 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 2), (⟨_, c864⟩, 1)] (by decide +kernel)

private theorem c1218 : Nat.Prime 9999995699 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c11⟩, 1), (⟨_, c143⟩, 1), (⟨_, c219⟩, 1)] (by decide +kernel)

private theorem c1219 : Nat.Prime 9999995701 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c926⟩, 1)] (by decide +kernel)

private theorem c1220 : Nat.Prime 10199996327 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c22⟩, 1), (⟨_, c855⟩, 1)] (by decide +kernel)

private theorem c1221 : Nat.Prime 10199996329 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c7⟩, 1), (⟨_, c55⟩, 1), (⟨_, c324⟩, 1)] (by decide +kernel)

private theorem c1222 : Nat.Prime 10199997551 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c986⟩, 1)] (by decide +kernel)

private theorem c1223 : Nat.Prime 10199997553 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c15⟩, 1), (⟨_, c664⟩, 1)] (by decide +kernel)

private theorem c1224 : Nat.Prime 10200022031 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c961⟩, 1)] (by decide +kernel)

private theorem c1225 : Nat.Prime 10200022033 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c78⟩, 1), (⟨_, c512⟩, 1)] (by decide +kernel)

private theorem c1226 : Nat.Prime 10500014909 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c28⟩, 1), (⟨_, c118⟩, 1), (⟨_, c520⟩, 1)] (by decide +kernel)

private theorem c1227 : Nat.Prime 11000001539 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c993⟩, 1)] (by decide +kernel)

private theorem c1228 : Nat.Prime 11000001541 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c903⟩, 1)] (by decide +kernel)

private theorem c1229 : Nat.Prime 11000022989 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c515⟩, 1), (⟨_, c590⟩, 1)] (by decide +kernel)

private theorem c1230 : Nat.Prime 11000022991 :=
  checked_lucas _ 19 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c930⟩, 1)] (by decide +kernel)

private theorem c1231 : Nat.Prime 11000024309 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 2), (⟨_, c5⟩, 1), (⟨_, c851⟩, 1)] (by decide +kernel)

private theorem c1232 : Nat.Prime 11000024311 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c16⟩, 1), (⟨_, c724⟩, 1)] (by decide +kernel)

private theorem c1233 : Nat.Prime 11200013327 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c18⟩, 1), (⟨_, c45⟩, 1), (⟨_, c55⟩, 1), (⟨_, c203⟩, 1)] (by decide +kernel)

private theorem c1234 : Nat.Prime 11200013329 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c929⟩, 1)] (by decide +kernel)

private theorem c1235 : Nat.Prime 11200015007 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c7⟩, 1), (⟨_, c9⟩, 1), (⟨_, c883⟩, 1)] (by decide +kernel)

private theorem c1236 : Nat.Prime 11200015009 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c702⟩, 1)] (by decide +kernel)

private theorem c1237 : Nat.Prime 12210647831 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c148⟩, 1), (⟨_, c768⟩, 1)] (by decide +kernel)

private theorem c1238 : Nat.Prime 12400009547 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c211⟩, 1), (⟨_, c839⟩, 1)] (by decide +kernel)

private theorem c1239 : Nat.Prime 12400009549 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c10⟩, 1), (⟨_, c928⟩, 1)] (by decide +kernel)

private theorem c1240 : Nat.Prime 12600002267 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c7⟩, 1), (⟨_, c10⟩, 1), (⟨_, c885⟩, 1)] (by decide +kernel)

private theorem c1241 : Nat.Prime 12600002269 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c6⟩, 1), (⟨_, c188⟩, 1), (⟨_, c229⟩, 1)] (by decide +kernel)

private theorem c1242 : Nat.Prime 12600028097 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 6), (⟨_, c32⟩, 1), (⟨_, c775⟩, 1)] (by decide +kernel)

private theorem c1243 : Nat.Prime 12600028099 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c967⟩, 1)] (by decide +kernel)

private theorem c1244 : Nat.Prime 12999989729 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c4⟩, 1), (⟨_, c21⟩, 1), (⟨_, c710⟩, 1)] (by decide +kernel)

private theorem c1245 : Nat.Prime 12999999869 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1099⟩, 1)] (by decide +kernel)

private theorem c1246 : Nat.Prime 12999999871 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c20⟩, 1), (⟨_, c25⟩, 1), (⟨_, c32⟩, 1)] (by decide +kernel)

private theorem c1247 : Nat.Prime 13000002989 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c49⟩, 1), (⟨_, c801⟩, 1)] (by decide +kernel)

private theorem c1248 : Nat.Prime 13000002991 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1), (⟨_, c244⟩, 1), (⟨_, c445⟩, 1)] (by decide +kernel)

private theorem c1249 : Nat.Prime 13200008051 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c16⟩, 1), (⟨_, c130⟩, 1), (⟨_, c342⟩, 1)] (by decide +kernel)

private theorem c1250 : Nat.Prime 13200008053 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c204⟩, 1), (⟨_, c392⟩, 1)] (by decide +kernel)

private theorem c1251 : Nat.Prime 13200012011 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c1043⟩, 1)] (by decide +kernel)

private theorem c1252 : Nat.Prime 13200012013 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c9⟩, 1), (⟨_, c77⟩, 1), (⟨_, c389⟩, 1)] (by decide +kernel)

private theorem c1253 : Nat.Prime 13399992629 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c4⟩, 1), (⟨_, c113⟩, 1), (⟨_, c709⟩, 1)] (by decide +kernel)

private theorem c1254 : Nat.Prime 13600003127 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c37⟩, 1), (⟨_, c257⟩, 1), (⟨_, c451⟩, 1)] (by decide +kernel)

private theorem c1255 : Nat.Prime 13600003129 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c244⟩, 1), (⟨_, c445⟩, 1)] (by decide +kernel)

private theorem c1256 : Nat.Prime 13800015041 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 6), (⟨_, c2⟩, 1), (⟨_, c3⟩, 3), (⟨_, c16⟩, 1), (⟨_, c234⟩, 1)] (by decide +kernel)

private theorem c1257 : Nat.Prime 13800015043 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c8⟩, 1), (⟨_, c880⟩, 1)] (by decide +kernel)

private theorem c1258 : Nat.Prime 14400002159 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1167⟩, 1)] (by decide +kernel)

private theorem c1259 : Nat.Prime 14400002161 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c910⟩, 1)] (by decide +kernel)

private theorem c1260 : Nat.Prime 14800025159 :=
  checked_lucas _ 19 [(⟨_, c0⟩, 1), (⟨_, c1170⟩, 1)] (by decide +kernel)

private theorem c1261 : Nat.Prime 14800025161 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 4), (⟨_, c2⟩, 1), (⟨_, c11⟩, 1), (⟨_, c616⟩, 1)] (by decide +kernel)

private theorem c1262 : Nat.Prime 15200005319 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c256⟩, 1), (⟨_, c823⟩, 1)] (by decide +kernel)

private theorem c1263 : Nat.Prime 15200005321 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c7⟩, 1), (⟨_, c541⟩, 1)] (by decide +kernel)

private theorem c1264 : Nat.Prime 15200024471 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c10⟩, 1), (⟨_, c940⟩, 1)] (by decide +kernel)

private theorem c1265 : Nat.Prime 15200024473 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c7⟩, 1), (⟨_, c14⟩, 1), (⟨_, c665⟩, 1)] (by decide +kernel)

private theorem c1266 : Nat.Prime 15399988757 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c7⟩, 1), (⟨_, c399⟩, 1), (⟨_, c483⟩, 1)] (by decide +kernel)

private theorem c1267 : Nat.Prime 15399988759 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 4), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c30⟩, 1), (⟨_, c400⟩, 1)] (by decide +kernel)

private theorem c1268 : Nat.Prime 15399996149 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c54⟩, 1), (⟨_, c901⟩, 1)] (by decide +kernel)

private theorem c1269 : Nat.Prime 15399996151 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c8⟩, 1), (⟨_, c9⟩, 1), (⟨_, c227⟩, 1)] (by decide +kernel)

private theorem c1270 : Nat.Prime 15400016939 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c11⟩, 1), (⟨_, c987⟩, 1)] (by decide +kernel)

private theorem c1271 : Nat.Prime 15400016941 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 2), (⟨_, c4⟩, 1), (⟨_, c10⟩, 1), (⟨_, c449⟩, 1)] (by decide +kernel)

private theorem c1272 : Nat.Prime 15400030337 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 7), (⟨_, c12⟩, 1), (⟨_, c47⟩, 1), (⟨_, c436⟩, 1)] (by decide +kernel)

private theorem c1273 : Nat.Prime 15400030339 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c3⟩, 1), (⟨_, c4⟩, 2), (⟨_, c28⟩, 1), (⟨_, c273⟩, 1)] (by decide +kernel)

private theorem c1274 : Nat.Prime 15600021527 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1177⟩, 1)] (by decide +kernel)

private theorem c1275 : Nat.Prime 15600021529 :=
  checked_lucas _ 23 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c116⟩, 1), (⟨_, c408⟩, 1)] (by decide +kernel)

private theorem c1276 : Nat.Prime 15600033851 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c6⟩, 1), (⟨_, c907⟩, 1)] (by decide +kernel)

private theorem c1277 : Nat.Prime 15600033853 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c966⟩, 1)] (by decide +kernel)

private theorem c1278 : Nat.Prime 15800003159 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c1178⟩, 1)] (by decide +kernel)

private theorem c1279 : Nat.Prime 15800003161 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c14⟩, 1), (⟨_, c21⟩, 1), (⟨_, c524⟩, 1)] (by decide +kernel)

private theorem c1280 : Nat.Prime 15960340079 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c1004⟩, 1)] (by decide +kernel)

private theorem c1281 : Nat.Prime 16000024319 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c199⟩, 1), (⟨_, c242⟩, 1), (⟨_, c243⟩, 1)] (by decide +kernel)

private theorem c1282 : Nat.Prime 16000024321 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 8), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c653⟩, 1)] (by decide +kernel)

private theorem c1283 : Nat.Prime 16000029119 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c9⟩, 1), (⟨_, c68⟩, 1), (⟨_, c745⟩, 1)] (by decide +kernel)

private theorem c1284 : Nat.Prime 16000029121 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c8⟩, 1), (⟨_, c736⟩, 1)] (by decide +kernel)

private theorem c1285 : Nat.Prime 16200018629 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c8⟩, 1), (⟨_, c9⟩, 1), (⟨_, c867⟩, 1)] (by decide +kernel)

private theorem c1286 : Nat.Prime 16200018631 :=
  checked_lucas _ 15 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 4), (⟨_, c2⟩, 1), (⟨_, c911⟩, 1)] (by decide +kernel)

private theorem c1287 : Nat.Prime 16200020411 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c286⟩, 1), (⟨_, c572⟩, 1)] (by decide +kernel)

private theorem c1288 : Nat.Prime 16200020413 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 4), (⟨_, c944⟩, 1)] (by decide +kernel)

private theorem c1289 : Nat.Prime 16400015579 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1187⟩, 1)] (by decide +kernel)

private theorem c1290 : Nat.Prime 16400015581 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1), (⟨_, c12⟩, 1), (⟨_, c716⟩, 1)] (by decide +kernel)

private theorem c1291 : Nat.Prime 16400027879 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c7⟩, 1), (⟨_, c925⟩, 1)] (by decide +kernel)

private theorem c1292 : Nat.Prime 16400027881 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 4), (⟨_, c2⟩, 1), (⟨_, c12⟩, 1), (⟨_, c616⟩, 1)] (by decide +kernel)

private theorem c1293 : Nat.Prime 16600033199 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c187⟩, 1), (⟨_, c747⟩, 1)] (by decide +kernel)

private theorem c1294 : Nat.Prime 16600033201 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c22⟩, 1), (⟨_, c634⟩, 1)] (by decide +kernel)

private theorem c1295 : Nat.Prime 17200025627 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c48⟩, 1), (⟨_, c863⟩, 1)] (by decide +kernel)

private theorem c1296 : Nat.Prime 17200025629 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c9⟩, 1), (⟨_, c13⟩, 1), (⟨_, c764⟩, 1)] (by decide +kernel)

private theorem c1297 : Nat.Prime 17399991647 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c7⟩, 1), (⟨_, c291⟩, 1), (⟨_, c619⟩, 1)] (by decide +kernel)

private theorem c1298 : Nat.Prime 17399991649 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c8⟩, 1), (⟨_, c9⟩, 1), (⟨_, c485⟩, 1)] (by decide +kernel)

private theorem c1299 : Nat.Prime 17999996759 :=
  checked_lucas _ 19 [(⟨_, c0⟩, 1), (⟨_, c123⟩, 1), (⟨_, c893⟩, 1)] (by decide +kernel)

private theorem c1300 : Nat.Prime 17999996761 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c941⟩, 1)] (by decide +kernel)

private theorem c1301 : Nat.Prime 18000035099 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c29⟩, 1), (⟨_, c108⟩, 1), (⟨_, c371⟩, 1)] (by decide +kernel)

private theorem c1302 : Nat.Prime 18000035101 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c68⟩, 1), (⟨_, c564⟩, 1)] (by decide +kernel)

private theorem c1303 : Nat.Prime 18599982887 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c223⟩, 1), (⟨_, c856⟩, 1)] (by decide +kernel)

private theorem c1304 : Nat.Prime 18599982889 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c10⟩, 1), (⟨_, c72⟩, 1), (⟨_, c571⟩, 1)] (by decide +kernel)

private theorem c1305 : Nat.Prime 18620080027 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c171⟩, 1), (⟨_, c816⟩, 1)] (by decide +kernel)

private theorem c1306 : Nat.Prime 18674856089 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 2), (⟨_, c79⟩, 1), (⟨_, c609⟩, 1)] (by decide +kernel)

private theorem c1307 : Nat.Prime 18999985559 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c18⟩, 1), (⟨_, c976⟩, 1)] (by decide +kernel)

private theorem c1308 : Nat.Prime 18999985561 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c7⟩, 1), (⟨_, c10⟩, 1), (⟨_, c672⟩, 1)] (by decide +kernel)

private theorem c1309 : Nat.Prime 19000032869 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1123⟩, 1)] (by decide +kernel)

private theorem c1310 : Nat.Prime 19000032871 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 2), (⟨_, c7⟩, 2), (⟨_, c192⟩, 1)] (by decide +kernel)

private theorem c1311 : Nat.Prime 19200008831 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c9⟩, 1), (⟨_, c28⟩, 1), (⟨_, c39⟩, 1), (⟨_, c287⟩, 1)] (by decide +kernel)

private theorem c1312 : Nat.Prime 19200008833 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 7), (⟨_, c1⟩, 1), (⟨_, c18⟩, 1), (⟨_, c112⟩, 1), (⟨_, c163⟩, 1)] (by decide +kernel)

private theorem c1313 : Nat.Prime 19599992747 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c21⟩, 1), (⟨_, c973⟩, 1)] (by decide +kernel)

private theorem c1314 : Nat.Prime 19599992749 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 3), (⟨_, c784⟩, 1)] (by decide +kernel)

private theorem c1315 : Nat.Prime 20200031309 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c16⟩, 1), (⟨_, c32⟩, 1), (⟨_, c729⟩, 1)] (by decide +kernel)

private theorem c1316 : Nat.Prime 20200031311 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c13⟩, 1), (⟨_, c25⟩, 1), (⟨_, c44⟩, 1), (⟨_, c129⟩, 1)] (by decide +kernel)

private theorem c1317 : Nat.Prime 20399995307 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c9⟩, 1), (⟨_, c184⟩, 1), (⟨_, c668⟩, 1)] (by decide +kernel)

private theorem c1318 : Nat.Prime 20399995309 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c22⟩, 1), (⟨_, c454⟩, 1)] (by decide +kernel)

private theorem c1319 : Nat.Prime 20400008567 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c15⟩, 2), (⟨_, c717⟩, 1)] (by decide +kernel)

private theorem c1320 : Nat.Prime 20400008569 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c942⟩, 1)] (by decide +kernel)

private theorem c1321 : Nat.Prime 20800021631 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c284⟩, 1), (⟨_, c727⟩, 1)] (by decide +kernel)

private theorem c1322 : Nat.Prime 20800021633 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 7), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c848⟩, 1)] (by decide +kernel)

private theorem c1323 : Nat.Prime 20800040351 :=
  checked_lucas _ 17 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c14⟩, 1), (⟨_, c21⟩, 1), (⟨_, c41⟩, 1), (⟨_, c107⟩, 1)] (by decide +kernel)

private theorem c1324 : Nat.Prime 20800040353 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c813⟩, 1)] (by decide +kernel)

private theorem c1325 : Nat.Prime 20999985509 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c13⟩, 1), (⟨_, c972⟩, 1)] (by decide +kernel)

private theorem c1326 : Nat.Prime 20999985511 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c963⟩, 1)] (by decide +kernel)

private theorem c1327 : Nat.Prime 21000023519 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c9⟩, 1), (⟨_, c16⟩, 1), (⟨_, c241⟩, 1), (⟨_, c256⟩, 1)] (by decide +kernel)

private theorem c1328 : Nat.Prime 21000023521 :=
  checked_lucas _ 58 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c13⟩, 1), (⟨_, c628⟩, 1)] (by decide +kernel)

private theorem c1329 : Nat.Prime 21000029819 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1226⟩, 1)] (by decide +kernel)

private theorem c1330 : Nat.Prime 21000029821 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c852⟩, 1)] (by decide +kernel)

private theorem c1331 : Nat.Prime 21599992439 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c8⟩, 1), (⟨_, c1005⟩, 1)] (by decide +kernel)

private theorem c1332 : Nat.Prime 21599992441 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1), (⟨_, c781⟩, 1)] (by decide +kernel)

private theorem c1333 : Nat.Prime 21799978199 :=
  checked_lucas _ 23 [(⟨_, c0⟩, 1), (⟨_, c27⟩, 1), (⟨_, c968⟩, 1)] (by decide +kernel)

private theorem c1334 : Nat.Prime 21799978201 :=
  checked_lucas _ 38 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 3), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1), (⟨_, c28⟩, 1)] (by decide +kernel)

private theorem c1335 : Nat.Prime 21999979319 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c13⟩, 1), (⟨_, c991⟩, 1)] (by decide +kernel)

private theorem c1336 : Nat.Prime 21999979321 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c8⟩, 1), (⟨_, c53⟩, 1), (⟨_, c265⟩, 1)] (by decide +kernel)

private theorem c1337 : Nat.Prime 22200002219 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c298⟩, 1), (⟨_, c826⟩, 1)] (by decide +kernel)

private theorem c1338 : Nat.Prime 22200002221 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c11⟩, 1), (⟨_, c756⟩, 1)] (by decide +kernel)

private theorem c1339 : Nat.Prime 22399987007 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c10⟩, 1), (⟨_, c26⟩, 1), (⟨_, c833⟩, 1)] (by decide +kernel)

private theorem c1340 : Nat.Prime 22399987009 :=
  checked_lucas _ 19 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c812⟩, 1)] (by decide +kernel)

private theorem c1341 : Nat.Prime 22400024639 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c166⟩, 1), (⟨_, c881⟩, 1)] (by decide +kernel)

private theorem c1342 : Nat.Prime 22400024641 :=
  checked_lucas _ 17 [(⟨_, c0⟩, 6), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 2), (⟨_, c10⟩, 1), (⟨_, c449⟩, 1)] (by decide +kernel)

private theorem c1343 : Nat.Prime 22566698779 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c5⟩, 2), (⟨_, c914⟩, 1)] (by decide +kernel)

private theorem c1344 : Nat.Prime 23400042119 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c13⟩, 1), (⟨_, c19⟩, 1), (⟨_, c842⟩, 1)] (by decide +kernel)

private theorem c1345 : Nat.Prime 23400042121 :=
  checked_lucas _ 43 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 2), (⟨_, c5⟩, 1), (⟨_, c18⟩, 1), (⟨_, c197⟩, 1)] (by decide +kernel)

private theorem c1346 : Nat.Prime 23500006109 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c8⟩, 2), (⟨_, c134⟩, 1), (⟨_, c434⟩, 1)] (by decide +kernel)

private theorem c1347 : Nat.Prime 23799996191 :=
  checked_lucas _ 19 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c238⟩, 1), (⟨_, c762⟩, 1)] (by decide +kernel)

private theorem c1348 : Nat.Prime 23799996193 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c3⟩, 3), (⟨_, c6⟩, 2), (⟨_, c12⟩, 1), (⟨_, c17⟩, 1)] (by decide +kernel)

private theorem c1349 : Nat.Prime 24000033359 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c1050⟩, 1)] (by decide +kernel)

private theorem c1350 : Nat.Prime 24000033361 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c339⟩, 1), (⟨_, c467⟩, 1)] (by decide +kernel)

private theorem c1351 : Nat.Prime 24600020171 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c11⟩, 1), (⟨_, c38⟩, 1), (⟨_, c233⟩, 1)] (by decide +kernel)

private theorem c1352 : Nat.Prime 24600020173 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c5⟩, 1), (⟨_, c12⟩, 1), (⟨_, c15⟩, 1), (⟨_, c191⟩, 1)] (by decide +kernel)

private theorem c1353 : Nat.Prime 25200021419 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c959⟩, 1)] (by decide +kernel)

private theorem c1354 : Nat.Prime 25200021421 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c11⟩, 1), (⟨_, c719⟩, 1)] (by decide +kernel)

private theorem c1355 : Nat.Prime 25599994367 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c465⟩, 1), (⟨_, c734⟩, 1)] (by decide +kernel)

private theorem c1356 : Nat.Prime 25599994369 :=
  checked_lucas _ 19 [(⟨_, c0⟩, 9), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c770⟩, 1)] (by decide +kernel)

private theorem c1357 : Nat.Prime 25600002047 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c294⟩, 1), (⟨_, c831⟩, 1)] (by decide +kernel)

private theorem c1358 : Nat.Prime 25600002049 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 11), (⟨_, c1⟩, 4), (⟨_, c631⟩, 1)] (by decide +kernel)

private theorem c1359 : Nat.Prime 25999979459 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1244⟩, 1)] (by decide +kernel)

private theorem c1360 : Nat.Prime 25999979461 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c92⟩, 1), (⟨_, c398⟩, 1)] (by decide +kernel)

private theorem c1361 : Nat.Prime 26199973799 :=
  checked_lucas _ 17 [(⟨_, c0⟩, 1), (⟨_, c36⟩, 1), (⟨_, c958⟩, 1)] (by decide +kernel)

private theorem c1362 : Nat.Prime 26199973801 :=
  checked_lucas _ 31 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 3), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c11⟩, 1), (⟨_, c31⟩, 1)] (by decide +kernel)

private theorem c1363 : Nat.Prime 26599972601 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 2), (⟨_, c974⟩, 1)] (by decide +kernel)

private theorem c1364 : Nat.Prime 26599972603 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c7⟩, 1), (⟨_, c13⟩, 1), (⟨_, c743⟩, 1)] (by decide +kernel)

private theorem c1365 : Nat.Prime 26600017289 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c5⟩, 2), (⟨_, c22⟩, 1), (⟨_, c666⟩, 1)] (by decide +kernel)

private theorem c1366 : Nat.Prime 26600017291 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c7⟩, 1), (⟨_, c66⟩, 1), (⟨_, c218⟩, 1)] (by decide +kernel)

private theorem c1367 : Nat.Prime 26799985259 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1253⟩, 1)] (by decide +kernel)

private theorem c1368 : Nat.Prime 26999999459 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c50⟩, 1), (⟨_, c946⟩, 1)] (by decide +kernel)

private theorem c1369 : Nat.Prime 26999999461 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c8⟩, 1), (⟨_, c684⟩, 1)] (by decide +kernel)

private theorem c1370 : Nat.Prime 27161760007 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c9⟩, 1), (⟨_, c945⟩, 1)] (by decide +kernel)

private theorem c1371 : Nat.Prime 27599991719 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c351⟩, 1), (⟨_, c642⟩, 1)] (by decide +kernel)

private theorem c1372 : Nat.Prime 27599991721 :=
  checked_lucas _ 47 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c8⟩, 1), (⟨_, c774⟩, 1)] (by decide +kernel)

private theorem c1373 : Nat.Prime 28199976593 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c1052⟩, 1)] (by decide +kernel)

private theorem c1374 : Nat.Prime 28954496539 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c4⟩, 1), (⟨_, c129⟩, 1), (⟨_, c645⟩, 1)] (by decide +kernel)

private theorem c1375 : Nat.Prime 29218514869 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c7⟩, 1), (⟨_, c275⟩, 1), (⟨_, c439⟩, 1)] (by decide +kernel)

private theorem c1376 : Nat.Prime 29399971187 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c21⟩, 1), (⟨_, c99⟩, 1), (⟨_, c686⟩, 1)] (by decide +kernel)

private theorem c1377 : Nat.Prime 29399971189 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c12⟩, 1), (⟨_, c134⟩, 1), (⟨_, c182⟩, 1)] (by decide +kernel)

private theorem c1378 : Nat.Prime 30200039561 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 1), (⟨_, c69⟩, 1), (⟨_, c807⟩, 1)] (by decide +kernel)

private theorem c1379 : Nat.Prime 30200039563 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c4⟩, 1), (⟨_, c35⟩, 1), (⟨_, c569⟩, 1)] (by decide +kernel)

private theorem c1380 : Nat.Prime 30599958689 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c5⟩, 1), (⟨_, c25⟩, 1), (⟨_, c738⟩, 1)] (by decide +kernel)

private theorem c1381 : Nat.Prime 30599958691 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c6⟩, 2), (⟨_, c636⟩, 1)] (by decide +kernel)

private theorem c1382 : Nat.Prime 30999986669 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c1032⟩, 1)] (by decide +kernel)

private theorem c1383 : Nat.Prime 30999986671 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c10⟩, 1), (⟨_, c926⟩, 1)] (by decide +kernel)

private theorem c1384 : Nat.Prime 31199954447 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c14⟩, 1), (⟨_, c908⟩, 1)] (by decide +kernel)

private theorem c1385 : Nat.Prime 31199954449 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c5⟩, 1), (⟨_, c13⟩, 1), (⟨_, c765⟩, 1)] (by decide +kernel)

private theorem c1386 : Nat.Prime 32200003541 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c12⟩, 1), (⟨_, c934⟩, 1)] (by decide +kernel)

private theorem c1387 : Nat.Prime 32200003543 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c8⟩, 1), (⟨_, c11⟩, 1), (⟨_, c37⟩, 1), (⟨_, c341⟩, 1)] (by decide +kernel)

private theorem c1388 : Nat.Prime 32600007497 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c205⟩, 1), (⟨_, c696⟩, 1)] (by decide +kernel)

private theorem c1389 : Nat.Prime 32600007499 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c37⟩, 1), (⟨_, c244⟩, 1), (⟨_, c445⟩, 1)] (by decide +kernel)

private theorem c1390 : Nat.Prime 32999987129 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c11⟩, 1), (⟨_, c87⟩, 1), (⟨_, c667⟩, 1)] (by decide +kernel)

private theorem c1391 : Nat.Prime 32999987131 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c40⟩, 2), (⟨_, c275⟩, 1)] (by decide +kernel)

private theorem c1392 : Nat.Prime 33599975807 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c55⟩, 1), (⟨_, c948⟩, 1)] (by decide +kernel)

private theorem c1393 : Nat.Prime 33599975809 :=
  checked_lucas _ 23 [(⟨_, c0⟩, 7), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c794⟩, 1)] (by decide +kernel)

private theorem c1394 : Nat.Prime 34199969561 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 1), (⟨_, c25⟩, 1), (⟨_, c877⟩, 1)] (by decide +kernel)

private theorem c1395 : Nat.Prime 34199969563 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c4⟩, 1), (⟨_, c7⟩, 1), (⟨_, c879⟩, 1)] (by decide +kernel)

private theorem c1396 : Nat.Prime 34800006611 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c1101⟩, 1)] (by decide +kernel)

private theorem c1397 : Nat.Prime 34800006613 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c9⟩, 1), (⟨_, c898⟩, 1)] (by decide +kernel)

private theorem c1398 : Nat.Prime 34800015659 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c575⟩, 1), (⟨_, c669⟩, 1)] (by decide +kernel)

private theorem c1399 : Nat.Prime 34800015661 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c9⟩, 1), (⟨_, c17⟩, 1), (⟨_, c687⟩, 1)] (by decide +kernel)

private theorem c1400 : Nat.Prime 34812484673 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 6), (⟨_, c3⟩, 1), (⟨_, c6⟩, 1), (⟨_, c12⟩, 1), (⟨_, c608⟩, 1)] (by decide +kernel)

private theorem c1401 : Nat.Prime 34999961849 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c80⟩, 1), (⟨_, c882⟩, 1)] (by decide +kernel)

private theorem c1402 : Nat.Prime 34999961851 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c887⟩, 1)] (by decide +kernel)

private theorem c1403 : Nat.Prime 35000039549 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1196⟩, 1)] (by decide +kernel)

private theorem c1404 : Nat.Prime 35000039551 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c3⟩, 1), (⟨_, c8⟩, 1), (⟨_, c18⟩, 1), (⟨_, c24⟩, 1), (⟨_, c47⟩, 1)] (by decide +kernel)

private theorem c1405 : Nat.Prime 35999976599 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c36⟩, 1), (⟨_, c970⟩, 1)] (by decide +kernel)

private theorem c1406 : Nat.Prime 35999976601 :=
  checked_lucas _ 29 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c2⟩, 2), (⟨_, c3⟩, 3), (⟨_, c566⟩, 1)] (by decide +kernel)

private theorem c1407 : Nat.Prime 37800005669 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c258⟩, 1), (⟨_, c830⟩, 1)] (by decide +kernel)

private theorem c1408 : Nat.Prime 37800005671 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c910⟩, 1)] (by decide +kernel)

private theorem c1409 : Nat.Prime 37999951739 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c46⟩, 1), (⟨_, c895⟩, 1)] (by decide +kernel)

private theorem c1410 : Nat.Prime 37999951741 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 3), (⟨_, c2⟩, 1), (⟨_, c7⟩, 1), (⟨_, c63⟩, 1), (⟨_, c425⟩, 1)] (by decide +kernel)

private theorem c1411 : Nat.Prime 38599985717 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c76⟩, 1), (⟨_, c915⟩, 1)] (by decide +kernel)

private theorem c1412 : Nat.Prime 38599985719 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c43⟩, 1), (⟨_, c784⟩, 1)] (by decide +kernel)

private theorem c1413 : Nat.Prime 38999966459 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c157⟩, 1), (⟨_, c761⟩, 1)] (by decide +kernel)

private theorem c1414 : Nat.Prime 38999966461 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c5⟩, 1), (⟨_, c873⟩, 1)] (by decide +kernel)

private theorem c1415 : Nat.Prime 39000037829 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1211⟩, 1)] (by decide +kernel)

private theorem c1416 : Nat.Prime 39000037831 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1), (⟨_, c7⟩, 1), (⟨_, c148⟩, 1), (⟨_, c332⟩, 1)] (by decide +kernel)

private theorem c1417 : Nat.Prime 42000018059 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c13⟩, 1), (⟨_, c99⟩, 1), (⟨_, c750⟩, 1)] (by decide +kernel)

private theorem c1418 : Nat.Prime 42000018061 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c98⟩, 1), (⟨_, c171⟩, 1)] (by decide +kernel)

private theorem c1419 : Nat.Prime 42205822003 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c1071⟩, 1)] (by decide +kernel)

private theorem c1420 : Nat.Prime 42799989299 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c12⟩, 1), (⟨_, c938⟩, 1)] (by decide +kernel)

private theorem c1421 : Nat.Prime 42799989301 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c8⟩, 1), (⟨_, c9⟩, 1), (⟨_, c27⟩, 1), (⟨_, c227⟩, 1)] (by decide +kernel)

private theorem c1422 : Nat.Prime 43999913759 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c58⟩, 1), (⟨_, c955⟩, 1)] (by decide +kernel)

private theorem c1423 : Nat.Prime 43999913761 :=
  checked_lucas _ 35 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c210⟩, 1), (⟨_, c322⟩, 1)] (by decide +kernel)

private theorem c1424 : Nat.Prime 45599957591 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c13⟩, 1), (⟨_, c253⟩, 1), (⟨_, c299⟩, 1)] (by decide +kernel)

private theorem c1425 : Nat.Prime 45599957593 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c7⟩, 2), (⟨_, c742⟩, 1)] (by decide +kernel)

private theorem c1426 : Nat.Prime 46599960389 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c34⟩, 1), (⟨_, c295⟩, 1), (⟨_, c487⟩, 1)] (by decide +kernel)

private theorem c1427 : Nat.Prime 46599960391 :=
  checked_lucas _ 12 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c29⟩, 1), (⟨_, c50⟩, 1), (⟨_, c567⟩, 1)] (by decide +kernel)

private theorem c1428 : Nat.Prime 46799934479 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 2), (⟨_, c11⟩, 1), (⟨_, c860⟩, 1)] (by decide +kernel)

private theorem c1429 : Nat.Prime 46799934481 :=
  checked_lucas _ 17 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1), (⟨_, c8⟩, 1), (⟨_, c34⟩, 1), (⟨_, c190⟩, 1)] (by decide +kernel)

private theorem c1430 : Nat.Prime 47000012219 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1346⟩, 1)] (by decide +kernel)

private theorem c1431 : Nat.Prime 47000012221 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c13⟩, 1), (⟨_, c14⟩, 1), (⟨_, c469⟩, 1)] (by decide +kernel)

private theorem c1432 : Nat.Prime 47399943119 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c1066⟩, 1)] (by decide +kernel)

private theorem c1433 : Nat.Prime 47399943121 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c21⟩, 1), (⟨_, c814⟩, 1)] (by decide +kernel)

private theorem c1434 : Nat.Prime 49564094009 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 3), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c936⟩, 1)] (by decide +kernel)

private theorem c1435 : Nat.Prime 49799922311 :=
  checked_lucas _ 23 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c35⟩, 1), (⟨_, c924⟩, 1)] (by decide +kernel)

private theorem c1436 : Nat.Prime 49799922313 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c22⟩, 1), (⟨_, c836⟩, 1)] (by decide +kernel)

private theorem c1437 : Nat.Prime 50399938007 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c27⟩, 1), (⟨_, c912⟩, 1)] (by decide +kernel)

private theorem c1438 : Nat.Prime 50399938009 :=
  checked_lucas _ 17 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c176⟩, 1), (⟨_, c581⟩, 1)] (by decide +kernel)

private theorem c1439 : Nat.Prime 53599970519 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1367⟩, 1)] (by decide +kernel)

private theorem c1440 : Nat.Prime 53599970521 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c7⟩, 1), (⟨_, c18⟩, 1), (⟨_, c611⟩, 1)] (by decide +kernel)

private theorem c1441 : Nat.Prime 55199937071 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c1143⟩, 1)] (by decide +kernel)

private theorem c1442 : Nat.Prime 55199937073 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c8⟩, 1), (⟨_, c759⟩, 1)] (by decide +kernel)

private theorem c1443 : Nat.Prime 56399953187 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1373⟩, 1)] (by decide +kernel)

private theorem c1444 : Nat.Prime 56399953189 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c9⟩, 1), (⟨_, c14⟩, 1), (⟨_, c829⟩, 1)] (by decide +kernel)

private theorem c1445 : Nat.Prime 57834183403 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c237⟩, 1), (⟨_, c777⟩, 1)] (by decide +kernel)

private theorem c1446 : Nat.Prime 60999990239 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c7⟩, 1), (⟨_, c978⟩, 1)] (by decide +kernel)

private theorem c1447 : Nat.Prime 60999990241 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 2), (⟨_, c6⟩, 1), (⟨_, c12⟩, 1), (⟨_, c17⟩, 2)] (by decide +kernel)

private theorem c1448 : Nat.Prime 61599956879 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c45⟩, 1), (⟨_, c135⟩, 1), (⟨_, c641⟩, 1)] (by decide +kernel)

private theorem c1449 : Nat.Prime 61599956881 :=
  checked_lucas _ 17 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c827⟩, 1)] (by decide +kernel)

private theorem c1450 : Nat.Prime 69624969347 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1400⟩, 1)] (by decide +kernel)

private theorem c1451 : Nat.Prime 73199773811 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c456⟩, 1), (⟨_, c707⟩, 1)] (by decide +kernel)

private theorem c1452 : Nat.Prime 73199773813 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c14⟩, 1), (⟨_, c17⟩, 1), (⟨_, c650⟩, 1)] (by decide +kernel)

private theorem c1453 : Nat.Prime 75434312477 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c386⟩, 1), (⟨_, c811⟩, 1)] (by decide +kernel)

private theorem c1454 : Nat.Prime 77199718991 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c1176⟩, 1)] (by decide +kernel)

private theorem c1455 : Nat.Prime 77199718993 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c31⟩, 1), (⟨_, c43⟩, 1), (⟨_, c348⟩, 1)] (by decide +kernel)

private theorem c1456 : Nat.Prime 80599883129 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c7⟩, 1), (⟨_, c12⟩, 1), (⟨_, c133⟩, 1), (⟨_, c453⟩, 1)] (by decide +kernel)

private theorem c1457 : Nat.Prime 80599883131 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c5⟩, 1), (⟨_, c10⟩, 1), (⟨_, c809⟩, 1)] (by decide +kernel)

private theorem c1458 : Nat.Prime 81318317081 :=
  checked_lucas _ 12 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c5⟩, 1), (⟨_, c22⟩, 1), (⟨_, c498⟩, 1)] (by decide +kernel)

private theorem c1459 : Nat.Prime 86999779019 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c252⟩, 1), (⟨_, c904⟩, 1)] (by decide +kernel)

private theorem c1460 : Nat.Prime 86999779021 :=
  checked_lucas _ 14 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c6⟩, 1), (⟨_, c9⟩, 1), (⟨_, c530⟩, 1)] (by decide +kernel)

private theorem c1461 : Nat.Prime 101999517539 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c16⟩, 1), (⟨_, c486⟩, 1), (⟨_, c537⟩, 1)] (by decide +kernel)

private theorem c1462 : Nat.Prime 101999517541 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c6⟩, 1), (⟨_, c7⟩, 2), (⟨_, c676⟩, 1)] (by decide +kernel)

private theorem c1463 : Nat.Prime 102199729169 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c9⟩, 1), (⟨_, c990⟩, 1)] (by decide +kernel)

private theorem c1464 : Nat.Prime 102199729171 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c20⟩, 1), (⟨_, c728⟩, 1)] (by decide +kernel)

private theorem c1465 : Nat.Prime 104799681407 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c517⟩, 1), (⟨_, c661⟩, 1)] (by decide +kernel)

private theorem c1466 : Nat.Prime 104799681409 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 7), (⟨_, c1⟩, 1), (⟨_, c25⟩, 1), (⟨_, c31⟩, 1), (⟨_, c481⟩, 1)] (by decide +kernel)

private theorem c1467 : Nat.Prime 121579723313 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c18⟩, 1), (⟨_, c30⟩, 1), (⟨_, c754⟩, 1)] (by decide +kernel)

private theorem c1468 : Nat.Prime 137357391761 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c2⟩, 1), (⟨_, c130⟩, 1), (⟨_, c805⟩, 1)] (by decide +kernel)

private theorem c1469 : Nat.Prime 201005793493 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c1073⟩, 1)] (by decide +kernel)

private theorem c1470 : Nat.Prime 215107286309 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c205⟩, 1), (⟨_, c931⟩, 1)] (by decide +kernel)

private theorem c1471 : Nat.Prime 288448416527 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c17⟩, 1), (⟨_, c1072⟩, 1)] (by decide +kernel)

private theorem c1472 : Nat.Prime 298162178749 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c457⟩, 1), (⟨_, c579⟩, 1)] (by decide +kernel)

private theorem c1473 : Nat.Prime 406200578023 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c1343⟩, 1)] (by decide +kernel)

private theorem c1474 : Nat.Prime 467341418989 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 5), (⟨_, c31⟩, 1), (⟨_, c841⟩, 1)] (by decide +kernel)

private theorem c1475 : Nat.Prime 497496703387 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c33⟩, 1), (⟨_, c1011⟩, 1)] (by decide +kernel)

private theorem c1476 : Nat.Prime 537111296801 :=
  checked_lucas _ 12 [(⟨_, c0⟩, 5), (⟨_, c2⟩, 2), (⟨_, c5⟩, 1), (⟨_, c9⟩, 1), (⟨_, c793⟩, 1)] (by decide +kernel)

private theorem c1477 : Nat.Prime 610532391551 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c1237⟩, 1)] (by decide +kernel)

private theorem c1478 : Nat.Prime 1033116867199 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c5⟩, 1), (⟨_, c168⟩, 1), (⟨_, c769⟩, 1)] (by decide +kernel)

private theorem c1479 : Nat.Prime 1074222593603 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1476⟩, 1)] (by decide +kernel)

private theorem c1480 : Nat.Prime 1122568290119 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c261⟩, 1), (⟨_, c905⟩, 1)] (by decide +kernel)

private theorem c1481 : Nat.Prime 1383738194693 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c3⟩, 1), (⟨_, c8⟩, 1), (⟨_, c18⟩, 1), (⟨_, c280⟩, 1), (⟨_, c400⟩, 1)] (by decide +kernel)

private theorem c1482 : Nat.Prime 1592153765633 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 8), (⟨_, c1156⟩, 1)] (by decide +kernel)

private theorem c1483 : Nat.Prime 1710855788497 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c67⟩, 1), (⟨_, c274⟩, 1), (⟨_, c521⟩, 1)] (by decide +kernel)

private theorem c1484 : Nat.Prime 2180859392669 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c4⟩, 1), (⟨_, c505⟩, 1), (⟨_, c797⟩, 1)] (by decide +kernel)

private theorem c1485 : Nat.Prime 2216558957447 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c333⟩, 1), (⟨_, c988⟩, 1)] (by decide +kernel)

private theorem c1486 : Nat.Prime 2460451583267 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c12⟩, 1), (⟨_, c13⟩, 1), (⟨_, c289⟩, 1), (⟨_, c648⟩, 1)] (by decide +kernel)

private theorem c1487 : Nat.Prime 4132467468797 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1478⟩, 1)] (by decide +kernel)

private theorem c1488 : Nat.Prime 6565305058903 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 3), (⟨_, c1467⟩, 1)] (by decide +kernel)

private theorem c1489 : Nat.Prime 18642831870079 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c5⟩, 1), (⟨_, c9⟩, 1), (⟨_, c1081⟩, 1)] (by decide +kernel)

private theorem c1490 : Nat.Prime 18692784832009 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c7⟩, 1), (⟨_, c511⟩, 1), (⟨_, c652⟩, 1)] (by decide +kernel)

private theorem c1491 : Nat.Prime 24794804812783 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c1487⟩, 1)] (by decide +kernel)

private theorem c1492 : Nat.Prime 32969437256923 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c7⟩, 1), (⟨_, c40⟩, 1), (⟨_, c84⟩, 1), (⟨_, c834⟩, 1)] (by decide +kernel)

private theorem c1493 : Nat.Prime 57417371594567 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c821⟩, 1), (⟨_, c884⟩, 1)] (by decide +kernel)

private theorem c1494 : Nat.Prime 66265481460193 :=
  checked_lucas _ 17 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c3⟩, 1), (⟨_, c40⟩, 1), (⟨_, c44⟩, 1), (⟨_, c822⟩, 1)] (by decide +kernel)

private theorem c1495 : Nat.Prime 171139255273061 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c64⟩, 1), (⟨_, c367⟩, 1), (⟨_, c844⟩, 1)] (by decide +kernel)

private theorem c1496 : Nat.Prime 185420918088863 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c18⟩, 1), (⟨_, c1481⟩, 1)] (by decide +kernel)

private theorem c1497 : Nat.Prime 226478662206149 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 2), (⟨_, c4⟩, 1), (⟨_, c23⟩, 1), (⟨_, c1445⟩, 1)] (by decide +kernel)

private theorem c1498 : Nat.Prime 255526514152691 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c4⟩, 1), (⟨_, c26⟩, 1), (⟨_, c612⟩, 1), (⟨_, c647⟩, 1)] (by decide +kernel)

private theorem c1499 : Nat.Prime 275039981830883 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c17⟩, 1), (⟨_, c22⟩, 1), (⟨_, c1370⟩, 1)] (by decide +kernel)

private theorem c1500 : Nat.Prime 324920053892153 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c7⟩, 1), (⟨_, c354⟩, 1), (⟨_, c470⟩, 1), (⟨_, c473⟩, 1)] (by decide +kernel)

private theorem c1501 : Nat.Prime 426747573032303 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c9⟩, 1), (⟨_, c85⟩, 1), (⟨_, c1280⟩, 1)] (by decide +kernel)

private theorem c1502 : Nat.Prime 439106931969613 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c649⟩, 1), (⟨_, c981⟩, 1)] (by decide +kernel)

private theorem c1503 : Nat.Prime 552476876036179 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c6⟩, 1), (⟨_, c607⟩, 1), (⟨_, c939⟩, 1)] (by decide +kernel)

private theorem c1504 : Nat.Prime 5327421991968277 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c6⟩, 1), (⟨_, c38⟩, 1), (⟨_, c80⟩, 1), (⟨_, c81⟩, 1), (⟨_, c675⟩, 1)] (by decide +kernel)

private theorem c1505 : Nat.Prime 78573881604302753 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 5), (⟨_, c159⟩, 1), (⟨_, c360⟩, 1), (⟨_, c995⟩, 1)] (by decide +kernel)

private theorem c1506 : Nat.Prime 107540388404140357 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c1501⟩, 1)] (by decide +kernel)

private theorem c1507 : Nat.Prime 178284107220618809 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c9⟩, 1), (⟨_, c69⟩, 1), (⟨_, c428⟩, 1), (⟨_, c980⟩, 1)] (by decide +kernel)

private theorem c1508 : Nat.Prime 219990374750031433 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c463⟩, 1), (⟨_, c689⟩, 1), (⟨_, c783⟩, 1)] (by decide +kernel)

private theorem c1509 : Nat.Prime 616760839406458031 :=
  checked_lucas _ 23 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c193⟩, 1), (⟨_, c239⟩, 1), (⟨_, c1306⟩, 1)] (by decide +kernel)

private theorem c1510 : Nat.Prime 1991556429958924291 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c2⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c9⟩, 1), (⟨_, c10⟩, 1), (⟨_, c41⟩, 1), (⟨_, c73⟩, 1), (⟨_, c853⟩, 1)] (by decide +kernel)

private theorem c1511 : Nat.Prime 2017315830151425313 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 4), (⟨_, c17⟩, 1), (⟨_, c23⟩, 1), (⟨_, c55⟩, 1), (⟨_, c1009⟩, 1)] (by decide +kernel)

private theorem c1512 : Nat.Prime 10100464795291468159 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c4⟩, 1), (⟨_, c36⟩, 1), (⟨_, c1500⟩, 1)] (by decide +kernel)

private theorem c1513 : Nat.Prime 58616115676809853739 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c71⟩, 1), (⟨_, c1505⟩, 1)] (by decide +kernel)

private theorem c1514 : Nat.Prime 65169475372909056343 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c25⟩, 1), (⟨_, c1506⟩, 1)] (by decide +kernel)

private theorem c1515 : Nat.Prime 108132021121860536329 :=
  checked_lucas _ 34 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 4), (⟨_, c4⟩, 1), (⟨_, c8⟩, 1), (⟨_, c51⟩, 1), (⟨_, c94⟩, 1), (⟨_, c540⟩, 1), (⟨_, c618⟩, 1)] (by decide +kernel)

private theorem c1516 : Nat.Prime 596200513270522847303 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c3⟩, 1), (⟨_, c4⟩, 1), (⟨_, c120⟩, 1), (⟨_, c604⟩, 1), (⟨_, c1434⟩, 1)] (by decide +kernel)

private theorem c1517 : Nat.Prime 1238958224122558577173 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c1078⟩, 1), (⟨_, c1419⟩, 1)] (by decide +kernel)

private theorem c1518 : Nat.Prime 1339769369694575895157 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 2), (⟨_, c8⟩, 1), (⟨_, c508⟩, 1), (⟨_, c1493⟩, 1)] (by decide +kernel)

private theorem c1519 : Nat.Prime 2996319663800894273971 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 1), (⟨_, c61⟩, 1), (⟨_, c106⟩, 1), (⟨_, c1503⟩, 1)] (by decide +kernel)

private theorem c1520 : Nat.Prime 4864300651766951949649 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 4), (⟨_, c1⟩, 1), (⟨_, c288⟩, 1), (⟨_, c954⟩, 1), (⟨_, c997⟩, 1)] (by decide +kernel)

private theorem c1521 : Nat.Prime 9210903627000922690453 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c30⟩, 1), (⟨_, c552⟩, 1), (⟨_, c1486⟩, 1)] (by decide +kernel)

private theorem c1522 : Nat.Prime 97222669106383127627149 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c13⟩, 1), (⟨_, c17⟩, 1), (⟨_, c979⟩, 1), (⟨_, c1305⟩, 1)] (by decide +kernel)

private theorem c1523 : Nat.Prime 2036258905585782305635787 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c715⟩, 1), (⟨_, c1510⟩, 1)] (by decide +kernel)

private theorem c1524 : Nat.Prime 7109093048019031036183189 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c3⟩, 2), (⟨_, c226⟩, 1), (⟨_, c442⟩, 1), (⟨_, c1502⟩, 1)] (by decide +kernel)

private theorem c1525 : Nat.Prime 48726800158192165871351629 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c7⟩, 1), (⟨_, c146⟩, 1), (⟨_, c962⟩, 1), (⟨_, c1485⟩, 1)] (by decide +kernel)

private theorem c1526 : Nat.Prime 60679544701277291543299703 :=
  checked_lucas _ 10 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c76⟩, 1), (⟨_, c1374⟩, 1), (⟨_, c1469⟩, 1)] (by decide +kernel)

private theorem c1527 : Nat.Prime 803740830477953582978584259 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c1453⟩, 1), (⟨_, c1504⟩, 1)] (by decide +kernel)

private theorem c1528 : Nat.Prime 2970665001477348171190628177 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c58⟩, 1), (⟨_, c95⟩, 1), (⟨_, c1517⟩, 1)] (by decide +kernel)

private theorem c1529 : Nat.Prime 4823994395720518026603879083 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 1), (⟨_, c500⟩, 1), (⟨_, c1522⟩, 1)] (by decide +kernel)

private theorem c1530 : Nat.Prime 11781794027719336420408663583 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c4⟩, 1), (⟨_, c55⟩, 1), (⟨_, c1523⟩, 1)] (by decide +kernel)

private theorem c1531 : Nat.Prime 36130411861768396738759476473 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 3), (⟨_, c3⟩, 1), (⟨_, c17⟩, 1), (⟨_, c98⟩, 1), (⟨_, c602⟩, 1), (⟨_, c989⟩, 1), (⟨_, c1024⟩, 1)] (by decide +kernel)

private theorem c1532 : Nat.Prime 8239094127100168468662882803039 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c11⟩, 1), (⟨_, c14⟩, 1), (⟨_, c603⟩, 1), (⟨_, c1518⟩, 1)] (by decide +kernel)

private theorem c1533 : Nat.Prime 16955786573317666383440365058423 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c5⟩, 1), (⟨_, c548⟩, 1), (⟨_, c913⟩, 1), (⟨_, c1509⟩, 1)] (by decide +kernel)

private theorem c1534 : Nat.Prime 85805995236661661383494930938831 :=
  checked_lucas _ 11 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c8⟩, 1), (⟨_, c849⟩, 1), (⟨_, c1006⟩, 1), (⟨_, c1496⟩, 1)] (by decide +kernel)

private theorem c1535 : Nat.Prime 111133966015531314169837157819209 :=
  checked_lucas _ 37 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 1), (⟨_, c47⟩, 1), (⟨_, c996⟩, 1), (⟨_, c1513⟩, 1)] (by decide +kernel)

private theorem c1536 : Nat.Prime 574532850542143222147631351049839 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c362⟩, 1), (⟨_, c1495⟩, 1), (⟨_, c1498⟩, 1)] (by decide +kernel)

private theorem c1537 : Nat.Prime 817422035011717560427690928074391 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 1), (⟨_, c771⟩, 1), (⟨_, c1526⟩, 1)] (by decide +kernel)

private theorem c1538 : Nat.Prime 65384168370336185974223137375389223 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c30⟩, 1), (⟨_, c1534⟩, 1)] (by decide +kernel)

private theorem c1539 : Nat.Prime 578662581506698308967845603596722051 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c2⟩, 2), (⟨_, c10⟩, 1), (⟨_, c64⟩, 1), (⟨_, c1021⟩, 1), (⟨_, c1516⟩, 1)] (by decide +kernel)

private theorem c1540 : Nat.Prime 975978489548396001039509919968293439 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c314⟩, 1), (⟨_, c1535⟩, 1)] (by decide +kernel)

private theorem c1541 : Nat.Prime 13050810677663295219660166428504986557 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c4⟩, 1), (⟨_, c59⟩, 1), (⟨_, c874⟩, 1), (⟨_, c1525⟩, 1)] (by decide +kernel)

private theorem c1542 : Nat.Prime 14486612024095567113850087023756201623 :=
  checked_lucas _ 5 [(⟨_, c0⟩, 1), (⟨_, c6⟩, 1), (⟨_, c418⟩, 1), (⟨_, c1490⟩, 1), (⟨_, c1511⟩, 1)] (by decide +kernel)

private theorem c1543 : Nat.Prime 45120704534524175659645486649668276841 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 3), (⟨_, c2⟩, 1), (⟨_, c19⟩, 1), (⟨_, c143⟩, 1), (⟨_, c1533⟩, 1)] (by decide +kernel)

private theorem c1544 : Nat.Prime 86919672144573402683100522142537209739 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c1542⟩, 1)] (by decide +kernel)

private theorem c1545 : Nat.Prime 154398673498852533468238780824733311821 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c751⟩, 1), (⟨_, c1468⟩, 1), (⟨_, c1514⟩, 1)] (by decide +kernel)

private theorem c1546 : Nat.Prime 175406139913355979311608171207085247423997 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c8⟩, 1), (⟨_, c503⟩, 1), (⟨_, c1497⟩, 1), (⟨_, c1515⟩, 1)] (by decide +kernel)

private theorem c1547 : Nat.Prime 1353293169871535103467531750979571046499329 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 10), (⟨_, c953⟩, 1), (⟨_, c1100⟩, 1), (⟨_, c1520⟩, 1)] (by decide +kernel)

private theorem c1548 : Nat.Prime 11289958406095882214746870579583907372678499 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 1), (⟨_, c17⟩, 1), (⟨_, c185⟩, 1), (⟨_, c861⟩, 1), (⟨_, c1473⟩, 1), (⟨_, c1512⟩, 1)] (by decide +kernel)

private theorem c1549 : Nat.Prime 34626546003442216032502413731759691248103457 :=
  checked_lucas _ 7 [(⟨_, c0⟩, 5), (⟨_, c1⟩, 1), (⟨_, c244⟩, 1), (⟨_, c264⟩, 1), (⟨_, c1175⟩, 1), (⟨_, c1524⟩, 1)] (by decide +kernel)

private theorem c1550 : Nat.Prime 106338957907767152926354626661426139063108453 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c5⟩, 2), (⟨_, c210⟩, 1), (⟨_, c646⟩, 1), (⟨_, c840⟩, 1), (⟨_, c897⟩, 1), (⟨_, c975⟩, 1), (⟨_, c1450⟩, 1)] (by decide +kernel)

private theorem c1551 : Nat.Prime 308037595243434324150869346291812164920605681 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 4), (⟨_, c2⟩, 1), (⟨_, c1474⟩, 1), (⟨_, c1532⟩, 1)] (by decide +kernel)

private theorem c1552 : Nat.Prime 17389283907286538013982075886050869326779736299 :=
  checked_lucas _ 3 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c88⟩, 1), (⟨_, c542⟩, 1), (⟨_, c1543⟩, 1)] (by decide +kernel)

private theorem c1553 : Nat.Prime 534251685977746277842422736763719344458741910629 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c789⟩, 1), (⟨_, c1484⟩, 1), (⟨_, c1531⟩, 1)] (by decide +kernel)

private theorem c1554 : Nat.Prime 3037509214756879606246146592675962339518268851677 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c17⟩, 1), (⟨_, c24⟩, 1), (⟨_, c414⟩, 1), (⟨_, c1458⟩, 1), (⟨_, c1470⟩, 1), (⟨_, c1508⟩, 1)] (by decide +kernel)

private theorem c1555 : Nat.Prime 10174820217982484033054174358945150711912626585209 :=
  checked_lucas _ 51 [(⟨_, c0⟩, 3), (⟨_, c1⟩, 2), (⟨_, c3⟩, 1), (⟨_, c19⟩, 1), (⟨_, c391⟩, 1), (⟨_, c584⟩, 1), (⟨_, c808⟩, 1), (⟨_, c1479⟩, 1), (⟨_, c1507⟩, 1)] (by decide +kernel)

private theorem c1556 : Nat.Prime 75289713487312826291598072907190966565801432550781 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c2⟩, 1), (⟨_, c1471⟩, 1), (⟨_, c1541⟩, 1)] (by decide +kernel)

private theorem c1557 : Nat.Prime 253114614102833333212762841624952960685451868697617199 :=
  checked_lucas _ 6 [(⟨_, c0⟩, 1), (⟨_, c1⟩, 2), (⟨_, c52⟩, 1), (⟨_, c640⟩, 1), (⟨_, c670⟩, 1), (⟨_, c1482⟩, 1), (⟨_, c1527⟩, 1)] (by decide +kernel)

private theorem c1558 : Nat.Prime 50526249968943403608399147445180775920312003165945089551 :=
  checked_lucas _ 13 [(⟨_, c0⟩, 1), (⟨_, c2⟩, 2), (⟨_, c90⟩, 1), (⟨_, c806⟩, 1), (⟨_, c937⟩, 1), (⟨_, c1051⟩, 1), (⟨_, c1530⟩, 1)] (by decide +kernel)

private theorem c1559 : Nat.Prime 1334626603734254359510070903138057482115650165747689751693 :=
  checked_lucas _ 2 [(⟨_, c0⟩, 2), (⟨_, c1⟩, 1), (⟨_, c11⟩, 1), (⟨_, c773⟩, 1), (⟨_, c1492⟩, 1), (⟨_, c1538⟩, 1)] (by decide +kernel)

private theorem c1560 : Nat.Prime 1765137791925156383883503131460763030077411440938962943987601424751430642325867565375713163332907092287487999999999999 :=
  checked_lucas _ 97 [(⟨_, c0⟩, 1), (⟨_, c35⟩, 1), (⟨_, c73⟩, 1), (⟨_, c249⟩, 1), (⟨_, c629⟩, 1), (⟨_, c755⟩, 1), (⟨_, c1002⟩, 1), (⟨_, c1494⟩, 1), (⟨_, c1528⟩, 1), (⟨_, c1553⟩, 1)] (by decide +kernel)

private theorem c1561 : Nat.Prime 1765137791925156383883503131460763030077411440938962943987601424751430642325867565375713163332907092287488000000000001 :=
  checked_lucas _ 223 [(⟨_, c0⟩, 25), (⟨_, c1⟩, 2), (⟨_, c2⟩, 12), (⟨_, c3⟩, 8), (⟨_, c4⟩, 8), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2), (⟨_, c72⟩, 2)] (by decide +kernel)

private theorem c1562 : Nat.Prime 65134897069851693843964189537235008474823799593440002643931234672019175287440851078326463437521016222719999999999999999 :=
  checked_lucas _ 101 [(⟨_, c0⟩, 1), (⟨_, c134⟩, 1), (⟨_, c288⟩, 1), (⟨_, c374⟩, 1), (⟨_, c438⟩, 1), (⟨_, c694⟩, 1), (⟨_, c832⟩, 1), (⟨_, c933⟩, 1), (⟨_, c950⟩, 1), (⟨_, c957⟩, 1), (⟨_, c1537⟩, 1), (⟨_, c1539⟩, 1)] (by decide +kernel)

private theorem c1563 : Nat.Prime 65134897069851693843964189537235008474823799593440002643931234672019175287440851078326463437521016222720000000000000001 :=
  checked_lucas _ 97 [(⟨_, c0⟩, 25), (⟨_, c1⟩, 2), (⟨_, c2⟩, 16), (⟨_, c3⟩, 8), (⟨_, c4⟩, 6), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2), (⟨_, c150⟩, 2)] (by decide +kernel)

private theorem c1564 : Nat.Prime 232617328068323148814897983121712912739297027735507394039807283967749160567192049084824402934608608534274047999999999999 :=
  checked_lucas _ 101 [(⟨_, c0⟩, 1), (⟨_, c28⟩, 1), (⟨_, c46⟩, 1), (⟨_, c311⟩, 1), (⟨_, c484⟩, 1), (⟨_, c850⟩, 1), (⟨_, c919⟩, 1), (⟨_, c1007⟩, 1), (⟨_, c1488⟩, 1), (⟨_, c1489⟩, 1), (⟨_, c1521⟩, 1), (⟨_, c1540⟩, 1)] (by decide +kernel)

private theorem c1565 : Nat.Prime 232617328068323148814897983121712912739297027735507394039807283967749160567192049084824402934608608534274048000000000001 :=
  checked_lucas _ 101 [(⟨_, c0⟩, 25), (⟨_, c1⟩, 4), (⟨_, c2⟩, 12), (⟨_, c3⟩, 10), (⟨_, c4⟩, 6), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 4), (⟨_, c14⟩, 2), (⟨_, c15⟩, 4), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2)] (by decide +kernel)

private theorem c1566 : Nat.Prime 272084222253584671270793383429281409734077099446451548354861353831337114516711526878557961056239749221580799999999999999 :=
  checked_lucas _ 101 [(⟨_, c0⟩, 1), (⟨_, c421⟩, 1), (⟨_, c778⟩, 1), (⟨_, c1472⟩, 1), (⟨_, c1550⟩, 1), (⟨_, c1557⟩, 1)] (by decide +kernel)

private theorem c1567 : Nat.Prime 272084222253584671270793383429281409734077099446451548354861353831337114516711526878557961056239749221580800000000000001 :=
  checked_lucas _ 239 [(⟨_, c0⟩, 33), (⟨_, c1⟩, 2), (⟨_, c2⟩, 14), (⟨_, c3⟩, 8), (⟨_, c4⟩, 6), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2), (⟨_, c110⟩, 2)] (by decide +kernel)

private theorem c1568 : Nat.Prime 490989013213630455437354981106669939348982583639666550111077745334562040940862107164088246706761993591922687999999999999 :=
  checked_lucas _ 97 [(⟨_, c0⟩, 1), (⟨_, c89⟩, 1), (⟨_, c136⟩, 1), (⟨_, c308⟩, 1), (⟨_, c726⟩, 1), (⟨_, c875⟩, 1), (⟨_, c1477⟩, 1), (⟨_, c1547⟩, 1), (⟨_, c1549⟩, 1)] (by decide +kernel)

private theorem c1569 : Nat.Prime 490989013213630455437354981106669939348982583639666550111077745334562040940862107164088246706761993591922688000000000001 :=
  checked_lucas _ 101 [(⟨_, c0⟩, 25), (⟨_, c1⟩, 4), (⟨_, c2⟩, 12), (⟨_, c3⟩, 12), (⟨_, c4⟩, 8), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 4), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2)] (by decide +kernel)

private theorem c1570 : Nat.Prime 528820000435741952238491241066477481576564441801372558993496596878211413799642542598229544389157626629324799999999999999 :=
  checked_lucas _ 101 [(⟨_, c0⟩, 1), (⟨_, c866⟩, 1), (⟨_, c1136⟩, 1), (⟨_, c1475⟩, 1), (⟨_, c1480⟩, 1), (⟨_, c1544⟩, 1), (⟨_, c1546⟩, 1)] (by decide +kernel)

private theorem c1571 : Nat.Prime 528820000435741952238491241066477481576564441801372558993496596878211413799642542598229544389157626629324800000000000001 :=
  checked_lucas _ 103 [(⟨_, c0⟩, 35), (⟨_, c1⟩, 2), (⟨_, c2⟩, 14), (⟨_, c3⟩, 8), (⟨_, c4⟩, 8), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 4), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2)] (by decide +kernel)

private theorem c1572 : Nat.Prime 699128494816285146516413291964013142556228707308293243856523247371510381435426447436220601210101680898867199999999999999 :=
  checked_lucas _ 97 [(⟨_, c0⟩, 1), (⟨_, c82⟩, 1), (⟨_, c658⟩, 1), (⟨_, c757⟩, 1), (⟨_, c1554⟩, 1), (⟨_, c1559⟩, 1)] (by decide +kernel)

private theorem c1573 : Nat.Prime 699128494816285146516413291964013142556228707308293243856523247371510381435426447436220601210101680898867200000000000001 :=
  checked_lucas _ 149 [(⟨_, c0⟩, 27), (⟨_, c1⟩, 2), (⟨_, c2⟩, 14), (⟨_, c3⟩, 8), (⟨_, c4⟩, 6), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2), (⟨_, c387⟩, 2)] (by decide +kernel)

private theorem c1574 : Nat.Prime 710907073698882048307594183867249787965019928424753426026562827446420279911900873909926907222022645080424447999999999999 :=
  checked_lucas _ 97 [(⟨_, c0⟩, 1), (⟨_, c52⟩, 1), (⟨_, c87⟩, 1), (⟨_, c423⟩, 1), (⟨_, c464⟩, 1), (⟨_, c718⟩, 1), (⟨_, c923⟩, 1), (⟨_, c1548⟩, 1), (⟨_, c1556⟩, 1)] (by decide +kernel)

private theorem c1575 : Nat.Prime 710907073698882048307594183867249787965019928424753426026562827446420279911900873909926907222022645080424448000000000001 :=
  checked_lucas _ 101 [(⟨_, c0⟩, 27), (⟨_, c1⟩, 2), (⟨_, c2⟩, 12), (⟨_, c3⟩, 8), (⟨_, c4⟩, 8), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2), (⟨_, c300⟩, 2)] (by decide +kernel)

private theorem c1576 : Nat.Prime 741252441934546065033299714803765776372410654681697244285771496449888149258571072930890929131601054549286911999999999999 :=
  checked_lucas _ 101 [(⟨_, c0⟩, 1), (⟨_, c161⟩, 1), (⟨_, c259⟩, 1), (⟨_, c427⟩, 1), (⟨_, c1020⟩, 1), (⟨_, c1551⟩, 1), (⟨_, c1558⟩, 1)] (by decide +kernel)

private theorem c1577 : Nat.Prime 741252441934546065033299714803765776372410654681697244285771496449888149258571072930890929131601054549286912000000000001 :=
  checked_lucas _ 103 [(⟨_, c0⟩, 25), (⟨_, c1⟩, 2), (⟨_, c2⟩, 12), (⟨_, c3⟩, 8), (⟨_, c4⟩, 6), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 4), (⟨_, c12⟩, 2), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2), (⟨_, c245⟩, 2)] (by decide +kernel)

private theorem c1578 : Nat.Prime 829013348086445501354337781508632588417273879543721477406075286973223086688289532944046469567704275050897407999999999999 :=
  checked_lucas _ 97 [(⟨_, c0⟩, 1), (⟨_, c638⟩, 1), (⟨_, c697⟩, 1), (⟨_, c1080⟩, 1), (⟨_, c1375⟩, 1), (⟨_, c1483⟩, 1), (⟨_, c1529⟩, 1), (⟨_, c1555⟩, 1)] (by decide +kernel)

private theorem c1579 : Nat.Prime 829013348086445501354337781508632588417273879543721477406075286973223086688289532944046469567704275050897408000000000001 :=
  checked_lucas _ 107 [(⟨_, c0⟩, 25), (⟨_, c1⟩, 2), (⟨_, c2⟩, 12), (⟨_, c3⟩, 10), (⟨_, c4⟩, 6), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2), (⟨_, c432⟩, 2)] (by decide +kernel)

private theorem c1580 : Nat.Prime 963537024065769184839746331271631140855719706727273003066654749240066029581596242936262092523271792053321727999999999999 :=
  checked_lucas _ 97 [(⟨_, c0⟩, 1), (⟨_, c36⟩, 1), (⟨_, c51⟩, 1), (⟨_, c103⟩, 1), (⟨_, c147⟩, 1), (⟨_, c232⟩, 1), (⟨_, c395⟩, 1), (⟨_, c731⟩, 1), (⟨_, c780⟩, 1), (⟨_, c872⟩, 1), (⟨_, c1034⟩, 1), (⟨_, c1499⟩, 1), (⟨_, c1519⟩, 1), (⟨_, c1545⟩, 1)] (by decide +kernel)

private theorem c1581 : Nat.Prime 963537024065769184839746331271631140855719706727273003066654749240066029581596242936262092523271792053321728000000000001 :=
  checked_lucas _ 227 [(⟨_, c0⟩, 29), (⟨_, c1⟩, 4), (⟨_, c2⟩, 12), (⟨_, c3⟩, 8), (⟨_, c4⟩, 6), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 2), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2), (⟨_, c385⟩, 2)] (by decide +kernel)

private theorem c1582 : Nat.Prime 981644844876990152366216625486586701347102564312601811576555887064189940558323517035141740044642120925388799999999999999 :=
  checked_lucas _ 97 [(⟨_, c0⟩, 1), (⟨_, c450⟩, 1), (⟨_, c560⟩, 1), (⟨_, c1025⟩, 1), (⟨_, c1079⟩, 1), (⟨_, c1491⟩, 1), (⟨_, c1536⟩, 1), (⟨_, c1552⟩, 1)] (by decide +kernel)

private theorem c1583 : Nat.Prime 981644844876990152366216625486586701347102564312601811576555887064189940558323517035141740044642120925388800000000000001 :=
  checked_lucas _ 101 [(⟨_, c0⟩, 25), (⟨_, c1⟩, 2), (⟨_, c2⟩, 14), (⟨_, c3⟩, 10), (⟨_, c4⟩, 6), (⟨_, c5⟩, 6), (⟨_, c6⟩, 4), (⟨_, c7⟩, 4), (⟨_, c8⟩, 4), (⟨_, c9⟩, 4), (⟨_, c10⟩, 4), (⟨_, c11⟩, 2), (⟨_, c12⟩, 2), (⟨_, c13⟩, 2), (⟨_, c14⟩, 2), (⟨_, c15⟩, 6), (⟨_, c16⟩, 2), (⟨_, c17⟩, 2), (⟨_, c18⟩, 2), (⟨_, c19⟩, 2), (⟨_, c20⟩, 2), (⟨_, c21⟩, 2), (⟨_, c22⟩, 2), (⟨_, c23⟩, 2)] (by decide +kernel)

theorem pairs_prime (t : ℕ) (ht : t ∈ ({4169, 25325, 47859, 51760, 69531, 72160, 82970, 83666, 85433, 90349, 97404, 98315} : Finset ℕ)) :
    0 < t ∧ (18*(2375314713970007959756383472299865270890012548416000000*t)^2+1).Prime ∧
      (18*(2375314713970007959756383472299865270890012548416000000*t)^2-1).Prime := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · exact ⟨by decide, c1561, c1560⟩
  · exact ⟨by decide, c1563, c1562⟩
  · exact ⟨by decide, c1565, c1564⟩
  · exact ⟨by decide, c1567, c1566⟩
  · exact ⟨by decide, c1569, c1568⟩
  · exact ⟨by decide, c1571, c1570⟩
  · exact ⟨by decide, c1573, c1572⟩
  · exact ⟨by decide, c1575, c1574⟩
  · exact ⟨by decide, c1577, c1576⟩
  · exact ⟨by decide, c1579, c1578⟩
  · exact ⟨by decide, c1581, c1580⟩
  · exact ⟨by decide, c1583, c1582⟩


private theorem block_100000000 (n : ℕ) (hl : 100000000 < n) (hu : n ≤ 100000015) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨31, 99999908, by decide, by decide, by decide, c1304, c1303⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨16, 99999955, by decide, by decide, by decide, c1208, c1207⟩
  · exact fun _ => ⟨33333309, 77, by decide, by decide, by decide, c1267, c1266⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨1, 100000003, by decide, by decide, by decide, c1013, c1012⟩
  · exact fun _ => ⟨33333319, 50, by decide, by decide, by decide, c1219, c1218⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333300, 109, by decide, by decide, by decide, c1334, c1333⟩
  · exact fun _ => ⟨52, 99999854, by decide, by decide, by decide, c1385, c1384⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨2, 100000006, by decide, by decide, by decide, c1036, c1035⟩
  · exact fun _ => ⟨33333333, 14, by decide, by decide, by decide, c1083, c1082⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨17, 99999964, by decide, by decide, by decide, c1221, c1220⟩
private theorem block_100000015 (n : ℕ) (hl : 100000015 < n) (hu : n ≤ 100000030) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333302, 110, by decide, by decide, by decide, c1336, c1335⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨51, 99999865, by decide, by decide, by decide, c1381, c1380⟩
  · exact fun _ => ⟨33333308, 95, by decide, by decide, by decide, c1308, c1307⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333332, 25, by decide, by decide, by decide, c1129, c1128⟩
  · exact fun _ => ⟨33333212, 386, by decide, by decide, by decide, c1455, c1454⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333268, 220, by decide, by decide, by decide, c1423, c1422⟩
  · exact fun _ => ⟨15, 99999980, by decide, by decide, by decide, c1200, c1199⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨17, 99999976, by decide, by decide, by decide, c1223, c1222⟩
  · exact fun _ => ⟨33333340, 8, by decide, by decide, by decide, c1047, c1046⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333299, 133, by decide, by decide, by decide, c1364, c1363⟩
private theorem block_100000030 (n : ℕ) (hl : 100000030 < n) (hu : n ≤ 100000045) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333300, 131, by decide, by decide, by decide, c1362, c1361⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨6, 100000015, by decide, by decide, by decide, c1103, c1102⟩
  · exact fun _ => ⟨33333338, 20, by decide, by decide, by decide, c1113, c1112⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨35, 99999931, by decide, by decide, by decide, c1326, c1325⟩
  · exact fun _ => ⟨170, 99999527, by decide, by decide, by decide, c1462, c1461⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨29, 99999952, by decide, by decide, by decide, c1298, c1297⟩
  · exact fun _ => ⟨33333344, 8, by decide, by decide, by decide, c1049, c1048⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333347, 1, by decide, by decide, by decide, c983, c982⟩
  · exact fun _ => ⟨33333343, 14, by decide, by decide, by decide, c1085, c1084⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨11, 100000012, by decide, by decide, by decide, c1158, c1157⟩
private theorem block_100000045 (n : ℕ) (hl : 100000045 < n) (hu : n ≤ 100000060) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333347, 5, by decide, by decide, by decide, c1027, c1026⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333333, 49, by decide, by decide, by decide, c1213, c1212⟩
  · exact fun _ => ⟨49, 99999902, by decide, by decide, by decide, c1377, c1376⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333307, 130, by decide, by decide, by decide, c1360, c1359⟩
  · exact fun _ => ⟨33333325, 77, by decide, by decide, by decide, c1269, c1268⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333314, 112, by decide, by decide, by decide, c1340, c1339⟩
  · exact fun _ => ⟨33333348, 11, by decide, by decide, by decide, c1068, c1067⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨122, 99999691, by decide, by decide, by decide, c1452, c1451⟩
  · exact fun _ => ⟨6, 100000040, by decide, by decide, by decide, c1105, c1104⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333352, 4, by decide, by decide, by decide, c1023, c1022⟩
private theorem block_100000060 (n : ℕ) (hl : 100000060 < n) (hu : n ≤ 100000075) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333321, 98, by decide, by decide, by decide, c1314, c1313⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333291, 190, by decide, by decide, by decide, c1410, c1409⟩
  · exact fun _ => ⟨33333333, 65, by decide, by decide, by decide, c1246, c1245⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333297, 175, by decide, by decide, by decide, c1402, c1401⟩
  · exact fun _ => ⟨33333347, 26, by decide, by decide, by decide, c1135, c1134⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333338, 55, by decide, by decide, by decide, c1228, c1227⟩
  · exact fun _ => ⟨11, 100000037, by decide, by decide, by decide, c1160, c1159⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨30, 99999982, by decide, by decide, by decide, c1300, c1299⟩
  · exact fun _ => ⟨36, 99999965, by decide, by decide, by decide, c1332, c1331⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨9, 100000048, by decide, by decide, by decide, c1138, c1137⟩
private theorem block_100000075 (n : ℕ) (hl : 100000075 < n) (hu : n ≤ 100000090) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333345, 41, by decide, by decide, by decide, c1186, c1185⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨8, 100000054, by decide, by decide, by decide, c1125, c1124⟩
  · exact fun _ => ⟨34, 99999977, by decide, by decide, by decide, c1318, c1317⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨21, 100000018, by decide, by decide, by decide, c1241, c1240⟩
  · exact fun _ => ⟨57, 99999911, by decide, by decide, by decide, c1395, c1394⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨4, 100000072, by decide, by decide, by decide, c1075, c1074⟩
  · exact fun _ => ⟨10, 100000055, by decide, by decide, by decide, c1145, c1144⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨24, 100000015, by decide, by decide, by decide, c1259, c1258⟩
  · exact fun _ => ⟨33333341, 65, by decide, by decide, by decide, c1248, c1247⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333357, 19, by decide, by decide, by decide, c1111, c1110⟩
private theorem block_100000090 (n : ℕ) (hl : 100000090 < n) (hu : n ≤ 100000105) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333341, 68, by decide, by decide, by decide, c1255, c1254⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨83, 99999844, by decide, by decide, by decide, c1436, c1435⟩
  · exact fun _ => ⟨78, 99999860, by decide, by decide, by decide, c1429, c1428⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨56, 99999928, by decide, by decide, by decide, c1393, c1392⟩
  · exact fun _ => ⟨2, 100000091, by decide, by decide, by decide, c1038, c1037⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333340, 79, by decide, by decide, by decide, c1279, c1278⟩
  · exact fun _ => ⟨11, 100000067, by decide, by decide, by decide, c1162, c1161⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333357, 31, by decide, by decide, by decide, c1155, c1154⟩
  · exact fun _ => ⟨33333328, 119, by decide, by decide, by decide, c1348, c1347⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333353, 46, by decide, by decide, by decide, c1204, c1203⟩
private theorem block_100000105 (n : ℕ) (hl : 100000105 < n) (hu : n ≤ 100000120) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333326, 128, by decide, by decide, by decide, c1356, c1355⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨46, 99999970, by decide, by decide, by decide, c1372, c1371⟩
  · exact fun _ => ⟨65, 99999914, by decide, by decide, by decide, c1414, c1413⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333345, 76, by decide, by decide, by decide, c1263, c1262⟩
  · exact fun _ => ⟨33333319, 155, by decide, by decide, by decide, c1383, c1382⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333358, 40, by decide, by decide, by decide, c1180, c1179⟩
  · exact fun _ => ⟨60, 99999935, by decide, by decide, by decide, c1406, c1405⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨79, 99999880, by decide, by decide, by decide, c1433, c1432⟩
  · exact fun _ => ⟨33333358, 44, by decide, by decide, by decide, c1198, c1197⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333373, 1, by decide, by decide, by decide, c985, c984⟩
private theorem block_100000120 (n : ℕ) (hl : 100000120 < n) (hu : n ≤ 100000135) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨37, 100000010, by decide, by decide, by decide, c1338, c1337⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333371, 10, by decide, by decide, by decide, c1059, c1058⟩
  · exact fun _ => ⟨8, 100000100, by decide, by decide, by decide, c1127, c1126⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨55, 99999961, by decide, by decide, by decide, c1391, c1390⟩
  · exact fun _ => ⟨22, 100000061, by decide, by decide, by decide, c1250, c1249⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨84, 99999877, by decide, by decide, by decide, c1438, c1437⟩
  · exact fun _ => ⟨1, 100000127, by decide, by decide, by decide, c1015, c1014⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333374, 10, by decide, by decide, by decide, c1061, c1060⟩
  · exact fun _ => ⟨45, 99999998, by decide, by decide, by decide, c1369, c1368⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨76, 99999907, by decide, by decide, by decide, c1425, c1424⟩
private theorem block_100000135 (n : ℕ) (hl : 100000135 < n) (hu : n ≤ 100000150) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333336, 128, by decide, by decide, by decide, c1358, c1357⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨1, 100000135, by decide, by decide, by decide, c1017, c1016⟩
  · exact fun _ => ⟨33333359, 62, by decide, by decide, by decide, c1239, c1238⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333366, 43, by decide, by decide, by decide, c1193, c1192⟩
  · exact fun _ => ⟨32, 100000046, by decide, by decide, by decide, c1312, c1311⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨34, 100000042, by decide, by decide, by decide, c1320, c1319⟩
  · exact fun _ => ⟨33333369, 38, by decide, by decide, by decide, c1174, c1173⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨5, 100000132, by decide, by decide, by decide, c1091, c1090⟩
  · exact fun _ => ⟨33333305, 233, by decide, by decide, by decide, c1427, c1426⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨14, 100000108, by decide, by decide, by decide, c1191, c1190⟩
private theorem block_100000150 (n : ℕ) (hl : 100000150 < n) (hu : n ≤ 100000165) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨2, 100000145, by decide, by decide, by decide, c1040, c1039⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333373, 34, by decide, by decide, by decide, c1166, c1165⟩
  · exact fun _ => ⟨10, 100000124, by decide, by decide, by decide, c1147, c1146⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333321, 193, by decide, by decide, by decide, c1412, c1411⟩
  · exact fun _ => ⟨22, 100000091, by decide, by decide, by decide, c1252, c1251⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333378, 25, by decide, by decide, by decide, c1131, c1130⟩
  · exact fun _ => ⟨33333383, 11, by decide, by decide, by decide, c1070, c1069⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨92, 99999886, by decide, by decide, by decide, c1442, c1441⟩
  · exact fun _ => ⟨33333383, 14, by decide, by decide, by decide, c1087, c1086⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333374, 43, by decide, by decide, by decide, c1195, c1194⟩
private theorem block_100000165 (n : ℕ) (hl : 100000165 < n) (hu : n ≤ 100000180) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333375, 41, by decide, by decide, by decide, c1189, c1188⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨10, 100000138, by decide, by decide, by decide, c1149, c1148⟩
  · exact fun _ => ⟨5, 100000154, by decide, by decide, by decide, c1094, c1093⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333377, 40, by decide, by decide, by decide, c1182, c1181⟩
  · exact fun _ => ⟨33333337, 161, by decide, by decide, by decide, c1387, c1386⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨4, 100000162, by decide, by decide, by decide, c1077, c1076⟩
  · exact fun _ => ⟨33333373, 56, by decide, by decide, by decide, c1234, c1233⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333365, 82, by decide, by decide, by decide, c1290, c1289⟩
  · exact fun _ => ⟨23, 100000109, by decide, by decide, by decide, c1257, c1256⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333391, 7, by decide, by decide, by decide, c1045, c1044⟩
private theorem block_100000180 (n : ℕ) (hl : 100000180 < n) (hu : n ≤ 100000195) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨145, 99999746, by decide, by decide, by decide, c1460, c1459⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨10, 100000153, by decide, by decide, by decide, c1151, c1150⟩
  · exact fun _ => ⟨33333393, 5, by decide, by decide, by decide, c1029, c1028⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333341, 163, by decide, by decide, by decide, c1389, c1388⟩
  · exact fun _ => ⟨33333370, 77, by decide, by decide, by decide, c1271, c1270⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333325, 214, by decide, by decide, by decide, c1421, c1420⟩
  · exact fun _ => ⟨33333378, 56, by decide, by decide, by decide, c1236, c1235⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨2, 100000186, by decide, by decide, by decide, c1042, c1041⟩
  · exact fun _ => ⟨58, 100000019, by decide, by decide, by decide, c1397, c1396⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333395, 10, by decide, by decide, by decide, c1064, c1063⟩
private theorem block_100000195 (n : ℕ) (hl : 100000195 < n) (hu : n ≤ 100000210) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨27, 100000115, by decide, by decide, by decide, c1286, c1285⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333355, 133, by decide, by decide, by decide, c1366, c1365⟩
  · exact fun _ => ⟨94, 99999917, by decide, by decide, by decide, c1444, c1443⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨15, 100000156, by decide, by decide, by decide, c1202, c1201⟩
  · exact fun _ => ⟨9, 100000175, by decide, by decide, by decide, c1140, c1139⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨63, 100000015, by decide, by decide, by decide, c1408, c1407⟩
  · exact fun _ => ⟨41, 100000082, by decide, by decide, by decide, c1352, c1351⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨27, 100000126, by decide, by decide, by decide, c1288, c1287⟩
  · exact fun _ => ⟨33333368, 104, by decide, by decide, by decide, c1322, c1321⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333396, 22, by decide, by decide, by decide, c1121, c1120⟩
private theorem block_100000210 (n : ℕ) (hl : 100000210 < n) (hu : n ≤ 100000225) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨42, 100000085, by decide, by decide, by decide, c1354, c1353⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333315, 268, by decide, by decide, by decide, c1440, c1439⟩
  · exact fun _ => ⟨33333389, 47, by decide, by decide, by decide, c1206, c1205⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨26, 100000138, by decide, by decide, by decide, c1275, c1274⟩
  · exact fun _ => ⟨35, 100000112, by decide, by decide, by decide, c1328, c1327⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨58, 100000045, by decide, by decide, by decide, c1399, c1398⟩
  · exact fun _ => ⟨33333232, 524, by decide, by decide, by decide, c1466, c1465⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333370, 112, by decide, by decide, by decide, c1342, c1341⟩
  · exact fun _ => ⟨6, 100000205, by decide, by decide, by decide, c1107, c1106⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨12, 100000189, by decide, by decide, by decide, c1169, c1168⟩
private theorem block_100000225 (n : ℕ) (hl : 100000225 < n) (hu : n ≤ 100000240) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨7, 100000205, by decide, by decide, by decide, c1118, c1117⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨6, 100000210, by decide, by decide, by decide, c1109, c1108⟩
  · exact fun _ => ⟨33333405, 14, by decide, by decide, by decide, c1089, c1088⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨10, 100000201, by decide, by decide, by decide, c1153, c1152⟩
  · exact fun _ => ⟨33333384, 80, by decide, by decide, by decide, c1282, c1281⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333399, 37, by decide, by decide, by decide, c1172, c1171⟩
  · exact fun _ => ⟨33333383, 86, by decide, by decide, by decide, c1296, c1295⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333387, 76, by decide, by decide, by decide, c1265, c1264⟩
  · exact fun _ => ⟨33333310, 308, by decide, by decide, by decide, c1449, c1448⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333397, 49, by decide, by decide, by decide, c1215, c1214⟩
private theorem block_100000240 (n : ℕ) (hl : 100000240 < n) (hu : n ≤ 100000255) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333412, 5, by decide, by decide, by decide, c1031, c1030⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨16, 100000195, by decide, by decide, by decide, c1210, c1209⟩
  · exact fun _ => ⟨33333390, 74, by decide, by decide, by decide, c1261, c1260⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333245, 511, by decide, by decide, by decide, c1464, c1463⟩
  · exact fun _ => ⟨35, 100000142, by decide, by decide, by decide, c1330, c1329⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨9, 100000222, by decide, by decide, by decide, c1142, c1141⟩
  · exact fun _ => ⟨33333410, 20, by decide, by decide, by decide, c1116, c1115⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333390, 82, by decide, by decide, by decide, c1292, c1291⟩
  · exact fun _ => ⟨70, 100000043, by decide, by decide, by decide, c1418, c1417⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333402, 49, by decide, by decide, by decide, c1217, c1216⟩
private theorem block_100000255 (n : ℕ) (hl : 100000255 < n) (hu : n ≤ 100000270) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨33333385, 101, by decide, by decide, by decide, c1316, c1315⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333285, 403, by decide, by decide, by decide, c1457, c1456⟩
  · exact fun _ => ⟨40, 100000139, by decide, by decide, by decide, c1350, c1349⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333342, 235, by decide, by decide, by decide, c1431, c1430⟩
  · exact fun _ => ⟨33333394, 80, by decide, by decide, by decide, c1284, c1283⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333403, 55, by decide, by decide, by decide, c1230, c1229⟩
  · exact fun _ => ⟨5, 100000250, by decide, by decide, by decide, c1096, c1095⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨17, 100000216, by decide, by decide, by decide, c1225, c1224⟩
  · exact fun _ => ⟨33333391, 95, by decide, by decide, by decide, c1310, c1309⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨3, 100000261, by decide, by decide, by decide, c1054, c1053⟩
private theorem block_100000270 (n : ℕ) (hl : 100000270 < n) (hu : n ≤ 100000285) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨1, 100000268, by decide, by decide, by decide, c1019, c1018⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨5, 100000258, by decide, by decide, by decide, c1098, c1097⟩
  · exact fun _ => ⟨33333399, 77, by decide, by decide, by decide, c1273, c1272⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333407, 55, by decide, by decide, by decide, c1232, c1231⟩
  · exact fun _ => ⟨33333425, 2, by decide, by decide, by decide, c999, c998⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨3, 100000270, by decide, by decide, by decide, c1056, c1055⟩
  · exact fun _ => ⟨33333426, 2, by decide, by decide, by decide, c1001, c1000⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333377, 151, by decide, by decide, by decide, c1379, c1378⟩
  · exact fun _ => ⟨33333400, 83, by decide, by decide, by decide, c1294, c1293⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨30, 100000195, by decide, by decide, by decide, c1302, c1301⟩
private theorem block_100000285 (n : ℕ) (hl : 100000285 < n) (hu : n ≤ 100000300) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  interval_cases n
  · exact fun _ => ⟨21, 100000223, by decide, by decide, by decide, c1243, c1242⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333371, 175, by decide, by decide, by decide, c1404, c1403⟩
  · exact fun _ => ⟨33333328, 305, by decide, by decide, by decide, c1447, c1446⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨11, 100000258, by decide, by decide, by decide, c1164, c1163⟩
  · exact fun _ => ⟨65, 100000097, by decide, by decide, by decide, c1416, c1415⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333423, 25, by decide, by decide, by decide, c1133, c1132⟩
  · exact fun _ => ⟨26, 100000217, by decide, by decide, by decide, c1277, c1276⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨39, 100000180, by decide, by decide, by decide, c1345, c1344⟩
  · exact fun _ => ⟨33333398, 104, by decide, by decide, by decide, c1324, c1323⟩
  · exact fun h => (h (by decide)).elim
  · exact fun _ => ⟨33333420, 40, by decide, by decide, by decide, c1184, c1183⟩

/-- All 200 eligible inputs have twin witnesses. -/
theorem window (n : ℕ) (hl : 100000000 < n) (hu : n ≤ 100000300) :
    ¬ 3 ∣ n → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  by_cases h : n ≤ 100000015
  · exact block_100000000 n (by omega) h
  by_cases h : n ≤ 100000030
  · exact block_100000015 n (by omega) h
  by_cases h : n ≤ 100000045
  · exact block_100000030 n (by omega) h
  by_cases h : n ≤ 100000060
  · exact block_100000045 n (by omega) h
  by_cases h : n ≤ 100000075
  · exact block_100000060 n (by omega) h
  by_cases h : n ≤ 100000090
  · exact block_100000075 n (by omega) h
  by_cases h : n ≤ 100000105
  · exact block_100000090 n (by omega) h
  by_cases h : n ≤ 100000120
  · exact block_100000105 n (by omega) h
  by_cases h : n ≤ 100000135
  · exact block_100000120 n (by omega) h
  by_cases h : n ≤ 100000150
  · exact block_100000135 n (by omega) h
  by_cases h : n ≤ 100000165
  · exact block_100000150 n (by omega) h
  by_cases h : n ≤ 100000180
  · exact block_100000165 n (by omega) h
  by_cases h : n ≤ 100000195
  · exact block_100000180 n (by omega) h
  by_cases h : n ≤ 100000210
  · exact block_100000195 n (by omega) h
  by_cases h : n ≤ 100000225
  · exact block_100000210 n (by omega) h
  by_cases h : n ≤ 100000240
  · exact block_100000225 n (by omega) h
  by_cases h : n ≤ 100000255
  · exact block_100000240 n (by omega) h
  by_cases h : n ≤ 100000270
  · exact block_100000255 n (by omega) h
  by_cases h : n ≤ 100000285
  · exact block_100000270 n (by omega) h
  exact block_100000285 n (by omega) hu



end NonmultipleCertificates


private theorem smooth_divisor_count : (2375314713970007959756383472299865270890012548416000000 : ℕ).divisors.card = 14491975680 := by
  let fs : List (ℕ × ℕ) := [(2, 12), (5, 6), (7, 4), (11, 3), (13, 3), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 1), (41, 1), (43, 1), (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1), (79, 1), (83, 1), (89, 1)]
  have he : 2375314713970007959756383472299865270890012548416000000 = (fs.map (fun f : ℕ × ℕ => f.1 ^ f.2)).prod := by decide
  rw [he, count_factors fs _ (by decide)]
  · decide
  · intro f hf
    have h : fs.all (fun g => decide g.1.Prime) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h f hf)

/-- Exact disjoint coverage from twelve certified twin-prime pairs. -/
theorem certified_nonmultiples :
    let L : ℕ := 2375314713970007959756383472299865270890012548416000000
    let T : Finset ℕ := {4169, 25325, 47859, 51760, 69531, 72160, 82970, 83666, 85433, 90349, 97404, 98315}
    let S := (T ×ˢ L.divisors).image (fun z => 9*L*(z.1^2*(L/z.2))+z.2)
    S.card = 173903708160 ∧ ∀ n ∈ S, 100000300 < n ∧ ¬ 3 ∣ n ∧
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n=3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
  intro L T S
  constructor
  · change ((T ×ˢ L.divisors).image _).card = _
    rw [modular_family_card L (by decide) T, show L.divisors.card = 14491975680 from smooth_divisor_count]
    have ht : T.card = 12 := by decide
    rw [ht]
  · exact fun _ hn => modular_family_witness L (by decide) (by decide) T NonmultipleCertificates.pairs_prime hn



/-- Count disjoint covered inputs without unfolding either of the large
divisor sets. The 200 short-interval inputs alternate between residues 2 and 1. -/
private theorem count_three_families (P Q : ℕ → Prop) (lift : ∀ n, Q n → P n)
    {A B : Finset ℕ}
    (hA : A.card = 43584805013 ∧ ∀ n ∈ A, 100000000 < n ∧ 3 ∣ n ∧ P n)
    (hB : B.card = 173903708160 ∧ ∀ n ∈ B, 100000300 < n ∧ ¬ 3 ∣ n ∧ Q n)
    (w : ∀ n, 100000000 < n → n ≤ 100000300 → ¬ 3 ∣ n → Q n) :
    ∃ S : Finset ℕ, S.card = 217488513373 ∧ ∀ n ∈ S, 100000000 < n ∧ P n := by
  let f (i : ℕ) := 100000001 + 3*(i/2) + 2*(i%2)
  let W := (Finset.range 200).image f
  have hW : W.card = 200 := by
    rw [show W = (Finset.range 200).image f from rfl, Finset.card_image_of_injOn, Finset.card_range]
    intro i _ j _ h
    dsimp [f] at h
    omega
  have hw {n : ℕ} (hn : n ∈ W) : 100000000 < n ∧ n ≤ 100000300 ∧ ¬ 3 ∣ n := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    have := Finset.mem_range.mp hi
    dsimp [f]; omega
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb => (hB.2 a hb).2.1 (hA.2 a ha).2.1
  have hWAB : Disjoint (A ∪ B) W := by
    apply Finset.disjoint_left.mpr
    intro n h hn
    obtain ha|hb := Finset.mem_union.mp h
    · exact (hw hn).2.2 (hA.2 n ha).2.1
    · exact (Nat.not_lt_of_ge (hw hn).2.1) (hB.2 n hb).1
  refine ⟨(A ∪ B) ∪ W, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hWAB, Finset.card_union_of_disjoint hAB, hA.1, hB.1, hW]
  · intro n hn
    rcases Finset.mem_union.mp hn with hab|hc
    · rcases Finset.mem_union.mp hab with ha|hb
      · exact ⟨(hA.2 n ha).1,(hA.2 n ha).2.2⟩
      · exact ⟨by have := (hB.2 n hb).1; omega,lift n (hB.2 n hb).2.2⟩
    · obtain ⟨hl,hu,h3⟩ := hw hc
      exact ⟨hl, lift n (w n hl hu h3)⟩

/-- Combined count for the original positive-summand twin-prime statement. -/
theorem certified_tail_inputs :
    ∃ S : Finset ℕ, S.card = 217488513373 ∧ ∀ n ∈ S, 100000000 < n ∧
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n=x+y ∧ (2*x*y+1).Prime ∧ (2*x*y-1).Prime := by
  apply count_three_families _ (fun n => ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n=3*a+b ∧
    (6*a*b+1).Prime ∧ (6*a*b-1).Prime) _ certified_family certified_nonmultiples
    NonmultipleCertificates.window
  rintro n ⟨a,b,ha,hb,he,hp,hm⟩
  have h : 2*(3*a)*b=6*a*b := by ring
  exact ⟨3*a,b,by omega,hb,he,h.symm ▸ hp,h.symm ▸ hm⟩

/-- At a sieving prime p ≥ 5, the exact number of excluded split residues is
the sum of the numbers of square roots of n²−2 and n²+2 in the residue field. -/
theorem excluded_residues {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (n : ZMod p) :
    ({a : ZMod p | 6*a*(n-3*a)=1 ∨ 6*a*(n-3*a) = -1}.toFinset.card : ℤ) =
      2 + quadraticChar (ZMod p) (n^2-2) + quadraticChar (ZMod p) (n^2+2) := by
  classical
  let f (a : ZMod p) := 6*a-n
  let S (c : ZMod p) := {x : ZMod p | x^2=c}.toFinset
  let A := {a : ZMod p | 6*a*(n-3*a)=1 ∨ 6*a*(n-3*a) = -1}.toFinset
  have hcast {k : ℕ} (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 :=
    fun hz => (Nat.not_dvd_of_pos_of_lt hk hkp) ((ZMod.natCast_eq_zero_iff k p).mp hz)
  have h2 : (2 : ZMod p) ≠ 0 := hcast (k := 2) (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := hcast (k := 3) (by decide) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := hcast (k := 4) (by decide) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by convert mul_ne_zero h2 h3 using 1; norm_num
  have hf : Function.Injective f := fun a b h => mul_left_cancel₀ h6 (sub_left_inj.mp h)
  have identity (a : ZMod p) : (f a)^2 = n^2-2*(6*a*(n-3*a)) := by dsimp [f]; ring
  have eqv (a : ZMod p) : a ∈ A ↔ f a ∈ S (n^2-2) ∪ S (n^2+2) := by
    simp only [A,S,Set.mem_toFinset,Set.mem_ofPred_eq,Finset.mem_union,identity]
    constructor
    · rintro (h|h)
      · left; rw [h]; ring
      · right; rw [h]; ring
    · rintro (h|h)
      · left; apply mul_left_cancel₀ h2; linear_combination -h
      · right; apply mul_left_cancel₀ h2; linear_combination -h
  have hs : A.image f = S (n^2-2) ∪ S (n^2+2) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact (eqv a).mp ha
    · intro hx
      have he : f ((x+n)/6) = x := by dsimp [f]; field_simp; ring
      exact Finset.mem_image.mpr ⟨_,(eqv _).mpr (by rw [he]; exact hx), he⟩
  have hdis : Disjoint (S (n^2-2)) (S (n^2+2)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [S,Set.mem_toFinset,Set.mem_ofPred_eq] at ha hb
    apply h4
    linear_combination ha - hb
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have cnt (c : ZMod p) : ((S c).card : ℤ)=quadraticChar (ZMod p) c + 1 :=
    quadraticChar_card_sqrts hchar c
  change (A.card : ℤ) = _
  rw [← Finset.card_image_of_injective A hf, hs, Finset.card_union_of_disjoint hdis, Nat.cast_add, cnt, cnt]
  ring

/-- At least p−4 split residues survive every individual prime sieve p ≥ 5. -/
theorem local_sieve_bound {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (n : ZMod p) :
    p-4 ≤ {a : ZMod p | 6*a*(n-3*a) ≠ 1 ∧ 6*a*(n-3*a) ≠ -1}.toFinset.card := by
  classical
  let A := {a : ZMod p | 6*a*(n-3*a)=1 ∨ 6*a*(n-3*a) = -1}.toFinset
  have bound (x : ZMod p) : quadraticChar (ZMod p) x ≤ 1 := by
    rcases quadraticChar_isQuadratic (ZMod p) x with h|h|h <;> omega
  have hc := excluded_residues hp n
  have hcard : A.card ≤ 4 := by
    change (A.card : ℤ) = _ at hc
    have h₁ := bound (n^2-2)
    have h₂ := bound (n^2+2)
    omega
  have he : {a : ZMod p | 6*a*(n-3*a) ≠ 1 ∧ 6*a*(n-3*a) ≠ -1}.toFinset =
      Finset.univ \ A := by ext x; simp [A, not_or]
  rw [he, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
  omega


/-- A uniform lower bound for the number of positive splits left by any finite
set of sieving primes ≥ 5. All splits here have both summands positive. -/
theorem simultaneous_sieve (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    (n : ℕ) (hn : 6*(∏ i : P, (i : ℕ)) ≤ n) :
    ∃ A : Finset ℕ, (∏ i : P, ((i : ℕ)-4)) ≤ A.card ∧
      ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ ∀ p ∈ P,
        (6*a*(n-3*a) : ℕ) % p ≠ 1 % p ∧ (6*a*(n-3*a)+1 : ℕ) % p ≠ 0 := by
  classical
  let instPrime (i : P) : Fact (Nat.Prime i.val) := ⟨(hP i i.property).1⟩
  let M := ∏ i : P, (i : ℕ)
  have hM : 0 < M := Finset.prod_pos fun i _ => (hP i i.property).1.pos
  let good (i : P) := {x : ZMod i.val | 6*x*((n : ZMod i.val)-3*x) ≠ 1 ∧
      6*x*((n : ZMod i.val)-3*x) ≠ -1}.toFinset
  let V := Fintype.piFinset good
  have hz (i : P) (_ : i ∈ (Finset.univ : Finset P)) : i.val ≠ 0 := (hP i i.property).1.ne_zero
  have hcop : Set.Pairwise (↑(Finset.univ : Finset P) : Set P) (fun (i j : P) => i.val.Coprime j.val) := by
    intro i _ j _ hij
    exact (Nat.coprime_primes (hP i i.property).1 (hP j j.property).1).mpr (mt Subtype.ext hij)
  let lift (f : ∀ i : P, ZMod i.val) :=
    Nat.chineseRemainderOfFinset (fun i => (f i).val) Subtype.val Finset.univ hz hcop
  have hcast (f : ∀ i : P, ZMod i.val) (i : P) : ((M+(lift f).val : ℕ) : ZMod i.val)=f i := by
    have hd : i.val ∣ M := Finset.dvd_prod_of_mem (fun j : P => j.val) (Finset.mem_univ i)
    have hr := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((lift f).property i (Finset.mem_univ i))
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff ..).mpr hd, zero_add, hr, ZMod.natCast_zmod_val]
  let enc (f : ∀ i : P, ZMod i.val) := M+(lift f).val
  have hinj : Function.Injective enc := by
    intro f g he
    funext i
    rw [← hcast f i, ← hcast g i]
    exact congrArg (fun a : ℕ => (a : ZMod i.val)) he
  refine ⟨V.image enc, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Fintype.card_piFinset]
    exact Finset.prod_le_prod' fun i _ => local_sieve_bound (hP i i.property).2 (n : ZMod i.val)
  · intro a ha
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha
    have hlo : M ≤ enc f := Nat.le_add_right _ _
    have hlt : (lift f).val < M := Nat.chineseRemainderOfFinset_lt_prod _ _ hz hcop
    have hup : 3*enc f < n := by dsimp [enc]; change 6*M ≤ n at hn; omega
    refine ⟨by omega,hup,?_⟩
    intro p hp
    let i : P := ⟨p,hp⟩
    have hc : (enc f : ZMod p) = f i := hcast f i
    have hg := Fintype.mem_piFinset.mp hf i
    have hgf : 6*f i*((n : ZMod p)-3*f i) ≠ 1 ∧ 6*f i*((n : ZMod p)-3*f i) ≠ -1 := by
      simpa only [good, Set.mem_toFinset, Set.mem_ofPred_eq] using hg
    have hval : ((6*enc f*(n-3*enc f) : ℕ) : ZMod p) = 6*f i*((n : ZMod p)-3*f i) := by
      push_cast [Nat.cast_sub (by omega : 3*enc f ≤ n)]
      rw [hc]
    constructor
    · intro hb
      have he := (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hb
      rw [hval, Nat.cast_one] at he
      exact hgf.1 he
    · intro hb
      have hd := Nat.dvd_iff_mod_eq_zero.mpr hb
      have he := (ZMod.natCast_eq_zero_iff _ p).mpr hd
      rw [Nat.cast_add, hval, Nat.cast_one] at he
      exact hgf.2 (eq_neg_of_add_eq_zero_left he)

/-- Between D=2^j and 2D the product of the primes divides (2D choose D).
Taking powers of 2 bounds the number of these primes. -/
theorem dyadic_prime_count (j : ℕ) :
    j * (((Finset.Ioc (2^j) (2*2^j)).filter Nat.Prime).card) ≤ 2*2^j := by
  let D := 2^j
  let P := (Finset.Ioc D (2*D)).filter Nat.Prime
  have hprod : (∏ p ∈ P, p) ∣ (D+D).choose D := by
    apply Finset.prod_primes_dvd
    · intro p hp; exact (Finset.mem_filter.mp hp).2.prime
    · intro p hp
      obtain ⟨hi,hp'⟩ := Finset.mem_filter.mp hp
      obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hi
      exact hp'.dvd_choose_add hl hl (by omega)
  have bound : D^P.card ≤ ∏ p ∈ P, p :=
    Finset.pow_card_le_prod P _ _ (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le)
  apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
  change 2^(j*P.card) ≤ 2^(2*D)
  rw [pow_mul]
  exact bound.trans ((Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_left D D)) hprod).trans
    (by simpa only [two_mul] using Nat.choose_le_two_pow (D+D) D))

/-- Bound hits in an initial interval by cutting it into blocks of length D.
The residues of M*(t+1) are distinct within each block. -/
private theorem progression_hits {p : ℕ} [Fact p.Prime] (M X D K : ℕ)
    (hpM : ¬ p ∣ M) (hD : 0 < D) (hDp : D ≤ p) (hX : X ≤ K*D) (S : Finset (ZMod p)) :
    ((Finset.range X).filter (fun t => ((M*(t+1) : ℕ) : ZMod p) ∈ S)).card ≤ K*S.card := by
  classical
  let block (j : ℕ) := (Finset.range D).filter
    (fun i => ((M*(j*D+i+1) : ℕ) : ZMod p) ∈ S)
  have hM : (M : ZMod p) ≠ 0 := fun h => hpM ((ZMod.natCast_eq_zero_iff M p).mp h)
  have hc (j : ℕ) : (block j).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun i => ((M*(j*D+i+1) : ℕ) : ZMod p))
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro a ha b hb he
      change ((M*(j*D+a+1) : ℕ) : ZMod p) = ((M*(j*D+b+1) : ℕ) : ZMod p) at he
      push_cast at he
      have eq := add_left_cancel (add_right_cancel (mul_left_cancel₀ hM he))
      have hab := (ZMod.natCast_eq_natCast_iff' a b p).mp eq
      have lt (i : ℕ) (hi : i ∈ block j) : i < p :=
        (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).trans_le hDp
      simpa [Nat.mod_eq_of_lt (lt a ha), Nat.mod_eq_of_lt (lt b hb)] using hab
  let covered := (Finset.range K).biUnion (fun j => (block j).image (fun i => j*D+i))
  have sub : (Finset.range X).filter (fun t => ((M*(t+1) : ℕ) : ZMod p) ∈ S) ⊆ covered := by
    intro t ht
    obtain ⟨hr,hv⟩ := Finset.mem_filter.mp ht
    have hlt := Finset.mem_range.mp hr
    have he : t/D*D+t%D=t := Nat.div_add_mod' t D
    refine Finset.mem_biUnion.mpr ⟨t/D, Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hD).mpr (by omega)), ?_⟩
    exact Finset.mem_image.mpr ⟨t%D, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ hD), by simpa only [he] using hv⟩, he⟩
  apply (Finset.card_le_card sub).trans
  simpa only [Finset.card_range] using
    Finset.card_biUnion_le_card_mul (Finset.range K) (fun j => (block j).image (fun i => j*D+i))
      S.card (fun j _ => Finset.card_image_le.trans (hc j))

/-- At most four residue classes of the split variable can be forbidden at a prime. -/
private theorem bad_card {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (n : ℕ) :
    {x : ZMod p | 6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1}.toFinset.card ≤ 4 := by
  have hc := excluded_residues hp (n : ZMod p)
  have bound (x : ZMod p) : quadraticChar (ZMod p) x ≤ 1 := by
    rcases quadraticChar_isQuadratic (ZMod p) x with h|h|h <;> omega
  have h₁ := bound ((n : ZMod p)^2-2)
  have h₂ := bound ((n : ZMod p)^2+2)
  omega

/-- Presieve the multiples of M. Each further prime removes at most four
residues per block. The surplus counts distinct surviving splits. -/
theorem presieved_progression_count (n M X z : ℕ) (P : Finset ℕ)
    (hM : 0 < M) (hroom : 3*M*X < n)
    (hsmall : ∀ p, p.Prime → p ≤ z → p ∣ 6*M ∨ p ∈ P)
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ M) :
    ∃ A : Finset ℕ, X ≤ A.card + ∑ p ∈ P, 4*((X+p-1)/p) ∧
      ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ a ≤ M*X ∧ ∀ p, p.Prime → p ≤ z →
        ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
  classical
  let bad (p t : ℕ) :=
    let x : ZMod p := (M*(t+1) : ℕ)
    6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1
  let hits (p : ℕ) := (Finset.range X).filter (bad p)
  have bound (p : ℕ) (hp : p ∈ P) : (hits p).card ≤ 4*((X+p-1)/p) := by
    obtain ⟨hprime,h5,hm⟩ := hP p hp
    let inst : Fact p.Prime := ⟨hprime⟩
    let S := {x : ZMod p | 6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1}.toFinset
    let K := (X+p-1)/p
    have hcap : X ≤ K*p := by
      have h := Nat.mod_add_div (X+p-1) p
      have := Nat.mod_lt (X+p-1) hprime.pos
      dsimp [K]; rw [Nat.mul_comm _ p]; omega
    have hb := progression_hits M X p K hm hprime.pos le_rfl hcap S
    have eq : hits p = (Finset.range X).filter (fun t => ((M*(t+1):ℕ) : ZMod p) ∈ S) := by
      ext; simp [hits,bad,S]
    rw [eq]
    exact hb.trans (by simpa only [Nat.mul_comm K] using Nat.mul_le_mul_left K (bad_card h5 n))
  let T := Finset.range X \ P.biUnion hits
  let f (t : ℕ) := M*(t+1)
  have hinj : Function.Injective f := by
    intro t u he
    exact Nat.succ_inj.mp (Nat.eq_of_mul_eq_mul_left hM he)
  refine ⟨T.image f, ?_, ?_⟩
  · have hbad := Finset.card_biUnion_le.trans (Finset.sum_le_sum bound)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_sdiff_of_subset, Finset.card_range]
    · omega
    · intro t ht
      obtain ⟨p,_,h⟩ := Finset.mem_biUnion.mp ht
      exact (Finset.mem_filter.mp h).1
  intro u hu
  obtain ⟨t,hgood,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨ht,htgood⟩ := Finset.mem_sdiff.mp hgood
  have htx := Finset.mem_range.mp ht
  let a := M*(t+1)
  have ha : 0 < a := Nat.mul_pos hM (by omega)
  have haX : a ≤ M*X := Nat.mul_le_mul_left M (by omega)
  have hlt : 3*a < n := by rw [Nat.mul_assoc] at hroom; omega
  let b := n-3*a
  have hb : 0 < b := by dsimp [b]; omega
  refine ⟨ha,hlt,haX,?_⟩
  intro p hp hpz
  let inst : Fact p.Prime := ⟨hp⟩
  let v := 6*a*b
  have hpos : 0 < v := by dsimp [v]; positivity
  have safe : (v : ZMod p) ≠ 1 ∧ (v : ZMod p) ≠ -1 := by
    rcases hsmall p hp hpz with hd | hmem
    · have hv : p ∣ v := by
        have he : v=(6*M)*((t+1)*b) := by dsimp [v,a]; ring
        rw [he]; exact dvd_mul_of_dvd_left hd _
      rw [(ZMod.natCast_eq_zero_iff ..).mpr hv]
      simp
    · have hg : ¬ bad p t := fun h => htgood (Finset.mem_biUnion.mpr
          ⟨p,hmem,Finset.mem_filter.mpr ⟨ht,h⟩⟩)
      change ¬ (6*(a : ZMod p)*((n : ZMod p)-3*a)=1 ∨ 6*(a : ZMod p)*((n : ZMod p)-3*a) = -1) at hg
      have he : (v : ZMod p) = 6*(a : ZMod p)*((n : ZMod p)-3*a) := by
        dsimp [v,b]; push_cast [Nat.cast_sub hlt.le]; rfl
      rw [he]; exact not_or.mp hg
  change ¬ p ∣ v-1 ∧ ¬ p ∣ v+1
  constructor
  · intro h
    have he := (ZMod.natCast_eq_zero_iff _ p).mpr h
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_eq_zero] at he
    exact safe.1 he
  · intro h
    have he := (ZMod.natCast_eq_zero_iff _ p).mpr h
    rw [Nat.cast_add, Nat.cast_one] at he
    exact safe.2 (eq_neg_of_add_eq_zero_left he)

/-- Sum the error budgets for dyadic prime intervals. A prime in (2^j,2^(j+1)]
meets at most 2^(J-j) blocks when the progression has length 2^J. -/
private theorem dyadic_budget (r s J : ℕ) (hJ : r+s ≤ J) :
    r*(∑ p ∈ (Finset.Ioc (2^r) (2^(r+s))).filter Nat.Prime, 4*((2^J+p-1)/p)) ≤
      8*s*2^J := by
  induction s with
  | zero => simp
  | succ s ih =>
    let j := r+s
    let D := 2^j
    let K := 2^(J-j)
    let P := (Finset.Ioc D (2*D)).filter Nat.Prime
    have hj : j ≤ J := by dsimp [j]; omega
    have he : D*K = 2^J := by dsimp [D,K]; rw [← pow_add, Nat.add_sub_of_le hj]
    have hD : 0 < D := by dsimp [D]; positivity
    have loc (p : ℕ) (hp : p ∈ P) : 4*((2^J+p-1)/p) ≤ 4*K := by
      have hlt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hpos : 0 < p := by omega
      apply Nat.mul_le_mul_left
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hpos).mpr
      have hprod := Nat.mul_le_mul_right K hlt.le
      rw [he, Nat.mul_comm p K] at hprod
      rw [Nat.succ_mul]; omega
    have localSum : r*(∑ p ∈ P, 4*((2^J+p-1)/p)) ≤ 8*2^J := by
      have hc : r*P.card ≤ 2*D :=
        (Nat.mul_le_mul_right P.card (show r ≤ j by dsimp [j]; omega)).trans (dyadic_prime_count j)
      calc
        _ ≤ r*(∑ _p ∈ P, 4*K) := Nat.mul_le_mul_left _ (Finset.sum_le_sum loc)
        _ = (r*P.card)*(4*K) := by simp [Nat.mul_assoc]
        _ ≤ (2*D)*(4*K) := Nat.mul_le_mul_right _ hc
        _ = _ := by rw [← he]; ring
    have hu : 2^(r+(s+1)) = 2*D := by dsimp [D,j]; rw [← Nat.add_assoc, pow_succ, Nat.mul_comm]
    have hi := ih (by omega)
    rw [hu, ← Finset.Ioc_union_Ioc_eq_Ioc
      (show 2^r ≤ D from Nat.pow_le_pow_right (by decide) (Nat.le_add_right r s)) (by omega : D ≤ 2*D),
      Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter
        (Finset.Ioc_disjoint_Ioc_of_le (le_refl D))), Nat.mul_add]
    change r*(∑ p ∈ (Finset.Ioc (2^r) (2^(r+s))).filter Nat.Prime, 4*((2^J+p-1)/p)) +
      r*(∑ p ∈ P, 4*((2^J+p-1)/p)) ≤ 8*(s+1)*2^J
    nlinarith only [hi,localSum]

/-- The sieve reaches 2^(r+s) with only the primes through 2^r in its modulus.
The total contribution of all s further dyadic bands is strictly below one full
progression when 8s < r. -/
theorem sieve_beyond_primorial (n r s : ℕ) (hr : 2 ≤ r) (hs : 8*s < r)
    (hroom : 3*primorial (2^r)*2^(r+s) < n) :
    ∃ A : Finset ℕ, (r-8*s)*2^(r+s) ≤ r*A.card ∧
      ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ a ≤ primorial (2^r)*2^(r+s) ∧ ∀ p, p.Prime → p ≤ 2^(r+s) →
        ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
  let B := 2^r
  let X := 2^(r+s)
  let P := (Finset.Ioc B X).filter Nat.Prime
  have hsmall (p : ℕ) (hp : p.Prime) (hz : p ≤ X) : p ∣ 6*primorial B ∨ p ∈ P := by
    by_cases h : p ≤ B
    · exact Or.inl (dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr h) _)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,hz⟩,hp⟩)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ primorial B := by
    obtain ⟨hrange,hprime⟩ := Finset.mem_filter.mp hp
    have hlo := (Finset.mem_Ioc.mp hrange).1
    have hB : 4 ≤ B := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hr
    exact ⟨hprime,by omega,fun h => (Nat.not_le_of_gt hlo) (hprime.dvd_primorial_iff.mp h)⟩
  obtain ⟨A,hcount,hw⟩ := presieved_progression_count n (primorial B) X X P (primorial_pos _) hroom hsmall hP
  refine ⟨A,?_,hw⟩
  have hsum := dyadic_budget r s (r+s) le_rfl
  change r*(∑ p ∈ P, 4*((X+p-1)/p)) ≤ 8*s*X at hsum
  have hmul := Nat.mul_le_mul_left r hcount
  rw [Nat.mul_add] at hmul
  have he : (r-8*s)*X + (8*s)*X = r*X := by rw [← Nat.add_mul, Nat.sub_add_cancel hs.le]
  change (r-8*s)*X ≤ r*A.card
  omega

/-- The small-input floor of the growing bound. The 360 multiples of 85085
are presieved through 17, and the seven remaining primes remove at most 352. -/
private theorem sieve_through_46 (n : ℕ) (hn : 100000000 < n) :
    ∃ A : Finset ℕ, 8 ≤ A.card ∧ ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ ∀ p, p.Prime → p ≤ 46 →
      ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
  let P : Finset ℕ := {19,23,29,31,37,41,43}
  have hsmall (p : ℕ) (hp : p.Prime) (hl : p ≤ 46) : p ∣ 6*85085 ∨ p ∈ P := by
    have h : ∀ p ∈ Finset.range 47, p.Prime → p ∣ 6*85085 ∨ p ∈ P := by decide
    exact h p (Finset.mem_range.mpr (by omega)) hp
  obtain ⟨A,hc,hw⟩ := presieved_progression_count n 85085 360 46 P (by decide) (by omega) hsmall (by decide)
  have hs : (∑ p ∈ P, 4*((360+p-1)/p)) = 352 := by decide
  rw [hs] at hc
  refine ⟨A,by omega,?_⟩
  intro a ha
  obtain ⟨h₁,h₂,_,h₃⟩ := hw a ha
  exact ⟨h₁,h₂,h₃⟩

private theorem eight_of_surplus {r s c : ℕ} (hr : 6 ≤ r) (hs : 8*s < r)
    (hc : (r-8*s)*2^(r+s) ≤ r*c) : 8 ≤ c := by
  have dbl (k : ℕ) (hk : 6 ≤ k) : 8*k ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have hz := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_add_right r s)
  have hcoef := Nat.le_mul_of_pos_left (2^(r+s)) (by omega : 0 < r-8*s)
  have hcard : 8*r ≤ r*c := (dbl r hr).trans (hz.trans (hcoef.trans hc))
  exact Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_comm 8 r] using hcard) (by omega : 0 < r)

/-- An input-dependent cutoff for simultaneous roughness. The parameter r is
the floor of the base-two logarithm of one quarter of the binary logarithm of n. -/
theorem growing_cutoff (n : ℕ) (hn : 100000000 < n) :
    let r := Nat.log 2 (Nat.log 2 n / 4)
    let z := max 46 (2^(r+(r-1)/8))
    ∃ A : Finset ℕ, 8 ≤ A.card ∧ ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ ∀ p, p.Prime → p ≤ z →
      ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
  let L := Nat.log 2 n
  let r := Nat.log 2 (L/4)
  let B := 2^r
  let s := (r-1)/8
  have hL : 16 ≤ L := (Nat.le_log_iff_pow_le (by decide) (by omega : n ≠ 0)).mpr (by omega)
  have hr : 2 ≤ r := (Nat.le_log_iff_pow_le (by decide) (by omega : L/4 ≠ 0)).mpr (by omega)
  have hB : B ≤ L/4 := Nat.pow_log_le_self 2 (by omega)
  have hs : 8*s < r := by dsimp [s]; omega
  have hb : r < B := Nat.lt_two_pow_self
  have hexp : 2+2*B+(r+s) ≤ L := by omega
  have hsize : 3*primorial B*2^(r+s) < n := by
    calc
      _ ≤ 3*4^B*2^(r+s) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (primorial_le_four_pow _))
      _ < 4*4^B*2^(r+s) := by gcongr; norm_num
      _ = 2^(2+2*B+(r+s)) := by rw [pow_add 2 (2+2*B), pow_add 2 2 (2*B), pow_mul 2 2 B]; rfl
      _ ≤ 2^L := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  change ∃ A : Finset ℕ, 8 ≤ A.card ∧ ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ ∀ p, p.Prime →
    p ≤ max 46 (2^(r+s)) → ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1
  rcases le_total 46 (2^(r+s)) with h|h
  · rw [max_eq_right h]
    obtain ⟨A,hc,hw⟩ := sieve_beyond_primorial n r s hr hs hsize
    have hr6 : 6 ≤ r := by
      by_contra! hsmall
      have h0 : s=0 := by dsimp [s]; omega
      have hh := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show r ≤ 5 by omega)
      rw [h0,Nat.add_zero] at h; omega
    refine ⟨A,eight_of_surplus hr6 hs hc,?_⟩
    intro a ha
    obtain ⟨h₁,h₂,_,h₃⟩ := hw a ha
    exact ⟨h₁,h₂,h₃⟩
  · rw [max_eq_left h]; exact sieve_through_46 n hn

/-- A common integer rate bound for both choices of the summand size. -/
theorem parameterized_cutoff_rate (L k : ℕ) (hk : 0 < k) :
    let r := Nat.log 2 (L/(4*k))
    let z := 2^(r+(r-1)/8)
    L^9 ≤ 2^35*k^9*z^8 := by
  intro r z
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L/(4*k))
  have hh := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*k)).mp h
  change L < 2^(r+1)*(4*k) at hh
  have hB : L ≤ k*(8*2^r) := hh.le.trans (by rw [pow_succ]; ring_nf; rfl)
  have he : 3*9+r*9 ≤ 35+(r+(r-1)/8)*8 := by omega
  have hpow : (8*2^r)^9 ≤ 2^35*z^8 := calc
    _ = 2^(3*9+r*9) := by rw [mul_pow, pow_add, pow_mul, pow_mul]; rfl
    _ ≤ 2^(35+(r+(r-1)/8)*8) := Nat.pow_le_pow_right (by decide) he
    _ = _ := by rw [pow_add, pow_mul]
  calc
    _ ≤ (k*(8*2^r))^9 := Nat.pow_le_pow_left hB _
    _ = k^9*(8*2^r)^9 := mul_pow ..
    _ ≤ k^9*(2^35*z^8) := Nat.mul_le_mul_left _ hpow
    _ = _ := by ring

/-- The cutoff in growing_cutoff is at least (floor(log₂ n))^(9/8) / 2^(35/8). -/
theorem cutoff_rate (n : ℕ) :
    let L := Nat.log 2 n
    let r := Nat.log 2 (L/4)
    let z := max 46 (2^(r+(r-1)/8))
    L^9 ≤ 2^35*z^8 := by
  intro L r z
  have h := parameterized_cutoff_rate L 1 (by decide)
  simp only [mul_one, one_pow] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right ..) 8))

/-- Allow any fixed k ≥ 1. Keeping the first original summand 3a below
the kth root of n still permits a cutoff of order (log n)^(9/8). -/
theorem short_summand_sieve (n k : ℕ) (hk : 0 < k) (hn : 256*k ≤ Nat.log 2 n) :
    let r := Nat.log 2 (Nat.log 2 n / (4*k))
    let z := 2^(r+(r-1)/8)
    ∃ A : Finset ℕ, 8 ≤ A.card ∧ ∀ a ∈ A, 0 < a ∧ 3*a < n ∧ (3*a)^k < n ∧
      ∀ p, p.Prime → p ≤ z → ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
  intro r z
  let B := 2^r
  let s := (r-1)/8
  let L := Nat.log 2 n
  have h4 : 0 < 4*k := by omega
  have hlarge : 64 ≤ L/(4*k) := (Nat.le_div_iff_mul_le h4).mpr (by dsimp [L]; omega)
  have hr : 6 ≤ r := (Nat.le_log_iff_pow_le (by decide) (by omega : L/(4*k) ≠ 0)).mpr hlarge
  have hB : B ≤ L/(4*k) := Nat.pow_log_le_self 2 (by omega : L/(4*k) ≠ 0)
  have hBL := (Nat.le_div_iff_mul_le h4).mp hB
  have hpow : (4*B)*k ≤ L := by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hBL
  have hs : 8*s < r := by dsimp [s]; omega
  have hb : r < B := Nat.lt_two_pow_self
  have hexp : 2+2*B+(r+s) ≤ 4*B := by omega
  have hcap : 3*primorial B*z < 2^(4*B) := by
    calc
      _ ≤ 3*4^B*z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (primorial_le_four_pow _))
      _ < 4*4^B*z := by dsimp [z]; gcongr; norm_num
      _ = 2^(2+2*B+(r+s)) := by rw [pow_add 2 (2+2*B), pow_add 2 2 (2*B), pow_mul 2 2 B]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn; omega
  have hp : (3*primorial B*z)^k < n := calc
    _ < (2^(4*B))^k := Nat.pow_lt_pow_left hcap (by omega)
    _ = 2^((4*B)*k) := (pow_mul ..).symm
    _ ≤ 2^L := Nat.pow_le_pow_right (by decide) hpow
    _ ≤ n := Nat.pow_log_le_self _ hn0
  have hroom : 3*primorial B*z < n := (Nat.le_self_pow hk.ne' _).trans_lt hp
  obtain ⟨A,hc,hw⟩ := sieve_beyond_primorial n r s (by omega) hs hroom
  refine ⟨A,eight_of_surplus hr hs hc,?_⟩
  intro a ha
  obtain ⟨ha,hlt,hshort,hrough⟩ := hw a ha
  have he : 3*a ≤ 3*primorial B*z := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hshort
  exact ⟨ha,hlt,(Nat.pow_le_pow_left he _).trans_lt hp,hrough⟩

/-- If one of the two sifted candidates is composite, it has a prime factor
strictly above z whose 2k-th power is at most 3^k n^(k+1). -/
theorem residual_factor {n a k z v : ℕ} (ha : 0 < a) (hb : 3*a < n) (hshort : (3*a)^k < n)
    (hv : v = 6*a*(n-3*a)-1 ∨ v = 6*a*(n-3*a)+1)
    (hsift : ∀ p, p.Prime → p ≤ z → ¬ p ∣ v) (hc : ¬ v.Prime) :
    ∃ p, p.Prime ∧ p ∣ v ∧ z < p ∧ p^(2*k) ≤ 3^k*n^(k+1) := by
  let x := 3*a
  have hx : 0 < x := by dsimp [x]; omega
  have hp := Nat.mul_pos hx (show 0 < n-3*a by omega)
  have hm : 6*a*(n-3*a)=2*(x*(n-3*a)) := by dsimp [x]; ring
  have hlow : 1 < v := by
    have h3 : 3 ≤ x*(n-3*a) :=
      (show 3 ≤ x by dsimp [x]; omega).trans (Nat.le_mul_of_pos_right _ (by omega))
    rcases hv with h|h <;> omega
  have hle := Nat.mul_le_mul_left x (Nat.sub_le n (3*a))
  have hxn := Nat.mul_pos hx (show 0 < n by omega)
  have hupper : v ≤ 3*(x*n) := by rcases hv with h|h <;> omega
  have hp' := Nat.minFac_prime (by omega : v ≠ 1)
  have hd := Nat.minFac_dvd v
  refine ⟨v.minFac,hp',hd,by by_contra! h; exact hsift _ hp' h hd,?_⟩
  calc
    v.minFac^(2*k) = (v.minFac^2)^k := pow_mul ..
    _ ≤ (3*(x*n))^k := Nat.pow_le_pow_left ((Nat.minFac_sq_le_self (by omega) hc).trans hupper) _
    _ = 3^k*(x^k*n^k) := by simp only [mul_pow]
    _ ≤ 3^k*(n*n^k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hshort.le)
    _ = _ := by rw [pow_succ']


namespace PowerSieve
open Finset

/-- All the primes in T divide the difference, so their product does too. -/
private theorem same_residue {T : Finset ℕ} (hp : ∀ p ∈ T, p.Prime)
    {x y : ℕ} (h : ∀ p ∈ T, x%p = y%p) : x % (∏ p ∈ T, p) = y % (∏ p ∈ T, p) := by
  have forward (u v : ℕ) (hle : u ≤ v) (he : ∀ p ∈ T, u%p=v%p) :
      u ≡ v [MOD ∏ p ∈ T, p] := by
    apply (Nat.modEq_iff_dvd' hle).mpr
    exact Finset.prod_primes_dvd _ (fun p hq => (hp p hq).prime)
      (fun p hq => (Nat.modEq_iff_dvd' hle).mp (he p hq))
  rcases le_total x y with hle|hle
  · exact forward x y hle h
  · exact (forward y x hle fun p hq => (h p hq).symm).symm

private theorem mul_rate_budget {v x e r : ℝ} (hV : 0 ≤ v) (hx : 0 ≤ x)
    (he : 1 ≤ e) (hr : 0 ≤ r) :
    (1+e)*v*x ≤ ((1-r)+e*(1+3*r))*v*x := by
  have hh := mul_nonneg (sub_nonneg.mpr he) hr
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) hV) hx

/-- Quantitative error recurrence when deleting one more set of residues.
For a very short interval, nonnegativity and the preceding upper bound suffice. -/
private theorem error_step {u v y e old new deleted : ℝ}
    (hu : 0 ≤ u) (hu' : u < 1) (hv : 0 ≤ v) (hy : 0 ≤ y) (he : 0 ≤ e)
    (hold : |old - y*v| ≤ e*y*v) (hsplit : new = old - deleted)
    (hnew : 0 ≤ new) (hdel : 0 ≤ deleted)
    (hrec : 1 ≤ e ∨ |deleted - u*y*v| ≤ 3*e*u*y*v) :
    |new - y*((1-u)*v)| ≤ e*((1+3*u)/(1-u))*y*((1-u)*v) := by
  rw [show e*((1+3*u)/(1-u))*y*((1-u)*v) = e*(1+3*u)*y*v by
    have hne : 1-u ≠ 0 := by linarith
    field_simp]
  rcases hrec with h|h
  · have hm := mul_rate_budget hv hy h hu
    have hlow := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hy) hv
    have hterm := mul_nonneg (mul_nonneg (mul_nonneg he hu) hy) hv
    have hterm' := mul_nonneg (mul_nonneg hu hy) hv
    rw [abs_le] at hold ⊢
    constructor <;> linarith
  · rw [abs_le] at hold h ⊢
    constructor <;> linarith

/-- If every forbidden class has discrepancy bounded by 3e on restriction,
the union has the corresponding error multiplied by its local proportion. -/
private theorem fibers_error {s : Finset ℕ} (f : ℕ → ℝ) (p : ℕ) (v e y : ℝ)
    (h : ∀ b ∈ s, |f b - (y/p)*v| ≤ 3*e*(y/p)*v) :
    |(∑ b ∈ s, f b) - (s.card/(p:ℝ))*y*v| ≤ 3*e*(s.card/(p:ℝ))*y*v := by
  have hsum := (Finset.abs_sum_le_sum_abs (fun b => f b - (y/p)*v) s).trans (Finset.sum_le_sum h)
  rw [sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  rw [show (s.card/(p:ℝ))*y*v=(s.card:ℝ)*(y/p*v) by ring,
    show 3*e*(s.card/(p:ℝ))*y*v=(s.card:ℝ)*(3*e*(y/p)*v) by ring]
  exact hsum

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4000 in
/-- At least fifteen positive splits simultaneously avoid every prime through
2^j once n is at least 2^(38(j+1)+1). The cutoff is a fixed power of n. -/
theorem power_sieve (n j : ℕ) (hj : 2 ≤ j) (hn : 2^(38*(j+1)+1) ≤ n) :
    ∃ A : Finset ℕ, 15 ≤ A.card ∧ ∀ a ∈ A, 0 < a ∧ 3*a < n ∧
      ∀ p, p.Prime → p ≤ 2^j → ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
  /- Numbers remaining after the tests at the primes in P. -/
  let sift (B : ℕ → Finset ℕ) (A P : Finset ℕ) : Finset ℕ :=
    A.filter fun x => ∀ p ∈ P, x % p ∉ B p

  let rate (B : ℕ → Finset ℕ) (p : ℕ) : ℝ := (B p).card / (p : ℝ)

  let density (B : ℕ → Finset ℕ) (P : Finset ℕ) : ℝ :=
    ∏ p ∈ P, (1 - rate B p)

  /- The discrepancy of every choice of one residue at each prime is at most
  one. The real number Y is the length before rounding. -/
  let Uniform (A P : Finset ℕ) (Y : ℝ) : Prop :=
    ∀ T ⊆ P, ∀ r : ℕ → ℕ, (∀ p ∈ T, r p < p) →
      |((A.filter fun x => ∀ p ∈ T, x % p = r p).card : ℝ) -
        Y / (∏ p ∈ T, (p : ℝ))| ≤ 1

  have uniform_empty {A P : Finset ℕ} {Y : ℝ} (h : Uniform A P Y) :
      |(A.card : ℝ) - Y| ≤ 1 := by
    simpa using h ∅ (empty_subset _) (fun _ => 0) (by simp)

  have uniform_mono {A P Q : Finset ℕ} {Y : ℝ}
      (h : Uniform A P Y) (hs : Q ⊆ P) : Uniform A Q Y :=
    fun T hT => h T (hT.trans hs)

  have uniform_restrict {A P : Finset ℕ} {Y : ℝ} {p b : ℕ}
      (h : Uniform A (insert p P) Y) (hn : p ∉ P) (hb : b < p) :
      Uniform (A.filter (fun x => x % p = b)) P (Y/p) := by
    intro T hT r hr
    have hpt : p ∉ T := fun hp => hn (hT hp)
    let f (q : ℕ) := if q = p then b else r q
    have hs : ∀ q ∈ T, f q = r q := fun q hq => if_neg (by rintro rfl; exact hpt hq)
    have hvalid : ∀ q ∈ insert p T, f q < q := by
      intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · simpa [f] using hb
      · rw [hs q hq]; exact hr q hq
    have eq : (A.filter fun x => x % p = b).filter (fun x => ∀ q ∈ T, x % q = r q) =
        A.filter (fun x => ∀ q ∈ insert p T, x % q = f q) := by
      ext x
      simp only [mem_filter, forall_mem_insert, and_assoc]
      rw [show f p=b by simp [f]]
      exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun q =>
        forall_congr' fun hq => by rw [hs q hq]
    rw [eq]
    have H := h (insert p T) (insert_subset_insert p hT) f hvalid
    rw [prod_insert hpt] at H
    simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using H

  /- Splitting off a prime counts the previously surviving elements in its
  forbidden fibers exactly, with no assumption of independence. -/
  have split_count (B : ℕ → Finset ℕ) (A P : Finset ℕ) (p : ℕ) :
      ((sift B A (insert p P)).card : ℝ) = (sift B A P).card -
        ∑ b ∈ B p, ((sift B (A.filter (fun x => x%p=b)) P).card : ℝ) := by
    classical
    let W := sift B A P
    have he (b : ℕ) : sift B (A.filter (fun x => x%p=b)) P = W.filter (fun x => x%p=b) := by
      ext x
      simp [sift,W,and_assoc,and_comm]
    have hc : sift B A (insert p P) = W.filter (fun x => x%p ∉ B p) := by
      ext x
      simp [sift,W,and_left_comm,and_comm]
    have hcount := sum_card_fiberwise_eq_card_filter W (B p) (fun x => x%p)
    have htotal := card_filter_add_card_filter_not (s := W) (fun x => x%p ∈ B p)
    rw [hc, eq_sub_iff_add_eq]
    simp_rw [he]
    rw [← Nat.cast_sum, hcount, ← Nat.cast_add, add_comm, htotal]

  /- In X consecutive positions, any choice of one residue modulo each of a set
  of primes occurs either floor(X/M) or ceil(X/M) times, with M their product. -/
  have uniform_range (X : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
      Uniform (range X) P X := by
    intro T hT r hr
    have hprime (p : ℕ) (hq : p ∈ T) := hp p (hT hq)
    let M := ∏ p ∈ T, p
    have hM : 0 < M := Finset.prod_pos fun p hq => (hprime p hq).pos
    have hn (p : ℕ) (hq : p ∈ T) : id p ≠ 0 := (hprime p hq).ne_zero
    have hcop : Set.Pairwise (↑T : Set ℕ) Nat.Coprime := by
      intro p hp q hq hne; exact (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hne
    let c := Nat.chineseRemainderOfFinset r id T hn hcop
    have hc : c.val < M := Nat.chineseRemainderOfFinset_lt_prod r id hn hcop
    let S := (range X).filter fun x => ∀ p ∈ T, x%p=r p
    have lower : X/M ≤ S.card := by
      rw [← card_range (X/M)]
      apply card_le_card_of_injOn (fun t => M*t + c.val)
      · intro t ht
        have ht' := Finset.mem_range.mp ht
        have hle := Nat.mul_le_mul_left M (show t+1 ≤ X/M by omega)
        rw [Nat.mul_add, Nat.mul_one] at hle
        have hd := Nat.mul_div_le X M
        refine mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),?_⟩
        intro p hq
        have he : c.val % p = r p := Nat.mod_eq_of_modEq (c.property p hq) (hr p hq)
        have hpM : p ∣ M := Finset.dvd_prod_of_mem (fun p : ℕ => p) hq
        have hzero := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hpM t)
        rw [Nat.add_mod,hzero,zero_add,Nat.mod_mod,he]
      · intro i _ j _ h
        exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel h)
    have upper : S.card ≤ X/M + 1 := by
      rw [← card_range (X/M + 1)]
      apply card_le_card_of_injOn (fun x => x/M)
      · intro x hx
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hx).1).le))
      · intro x hx y hy h
        have he : x%M = y%M := same_residue hprime fun p hq =>
          ((mem_filter.mp hx).2 p hq).trans ((mem_filter.mp hy).2 p hq).symm
        change x/M=y/M at h
        have eq := Nat.mod_add_div x M
        rw [he, h, Nat.mod_add_div] at eq
        exact eq.symm
    have hM' : (0:ℝ) < M := by exact_mod_cast hM
    have hu : (X:ℝ)/M ≤ ↑(X/M)+1 := by
      apply (div_le_iff₀ hM').mpr
      exact_mod_cast (by rw [Nat.mul_comm]; exact (Nat.lt_mul_div_succ X hM).le :
        X ≤ (X/M+1)*M)
    have hl : ((X/M:ℕ):ℝ) ≤ (X:ℝ)/M := by
      apply (le_div_iff₀ hM').mpr
      exact_mod_cast Nat.div_mul_le_self X M
    have hl' : ((X/M:ℕ):ℝ) ≤ S.card := by exact_mod_cast lower
    have hu' : (S.card:ℝ) ≤ ((X/M:ℕ):ℝ)+1 := by exact_mod_cast upper
    rw [← Nat.cast_prod]
    change |(S.card:ℝ)-(X:ℝ)/M| ≤ 1
    rw [abs_le]
    constructor <;> linarith

  let band (j : ℕ) : Finset ℕ := (Ioc (2^j) (2*2^j)).filter Nat.Prime
  let primesTo (j : ℕ) : Finset ℕ := (Ioc 4 (2^j)).filter Nat.Prime

  /- Relative discrepancy budget at the start of the j-th dyadic interval,
  when the length prior to rounding is at least 2^N. -/
  let budget (j N : ℕ) : ℝ := (37*((j:ℝ)+1)/(N+1))^40

  have budget_pos (j N : ℕ) : 0 < budget j N := by unfold budget; positivity

  have budget_large {j N : ℕ} (h : N+1 ≤ 37*(j+1)) : 1 ≤ budget j N := by
    apply one_le_pow₀
    rw [one_le_div (by positivity)]
    exact_mod_cast h

  have budget_restrict {j N : ℕ} (h : 37*(j+1) ≤ N+1) :
      budget j (N-(j+1)) ≤ 3*budget j N := by
    have hle : j+1 ≤ N := by omega
    have hN : ((N:ℝ)+1) ≤ (37/36:ℝ)*((N-(j+1):ℕ)+1 : ℝ) := by
      have h' : (37:ℝ)*(j+1) ≤ (N:ℝ)+1 := by exact_mod_cast h
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
      linarith
    have hs : (37/36:ℝ)^40 ≤ 3 := by norm_num
    unfold budget
    calc
      _ ≤ ((37/36:ℝ)*(37*(j+1)/(N+1)))^40 := by
        apply pow_le_pow_left₀ (by positivity)
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hN (by positivity : (0:ℝ) ≤ 37*(j+1))]
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hs (by positivity)

  /- The unit rounding discrepancy at the empty sieve fits the starting budget. -/
  have budget_base (N : ℕ) : 1 ≤ budget 2 N * 2^N := by
    induction N with
    | zero => norm_num [budget]
    | succ N ih =>
      by_cases h : N+1+1 ≤ 37*(2+1)
      · exact one_le_mul_of_one_le_of_one_le (budget_large h) (one_le_pow₀ (by norm_num))
      have hratio : ((N:ℝ)+2) ≤ (61/60:ℝ)*((N:ℝ)+1) := by
        have hn : (110:ℝ) ≤ N := by exact_mod_cast (show 110 ≤ N by omega)
        linarith
      have hs : (61/60:ℝ)^40 ≤ 2 := by norm_num
      have hstep : budget 2 N ≤ 2*budget 2 (N+1) := by
        unfold budget
        push_cast
        calc
          _ ≤ ((61/60:ℝ)*(37*(2+1)/((N:ℝ)+1+1)))^40 := by
            apply pow_le_pow_left₀ (by positivity)
            rw [← mul_div_assoc]
            apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
            linarith
          _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hs (by positivity)
      rw [pow_succ]
      exact ih.trans (by nlinarith only [mul_le_mul_of_nonneg_right hstep (by positivity : (0:ℝ) ≤ 2^N)])

  /- The relative-error inflation from adjoining a prime whose forbidden
  proportion is u. It permits three times the previous error in the restricted problem. -/
  let factor (B : ℕ → Finset ℕ) (p : ℕ) : ℝ :=
    (1+3*rate B p)/(1-rate B p)

  have rate_nonneg (B : ℕ → Finset ℕ) (p : ℕ) : 0 ≤ rate B p := by
    unfold rate; positivity

  have rate_lt_one {B : ℕ → Finset ℕ} {p : ℕ} (hp : 5 ≤ p) (hc : (B p).card ≤ 4) :
      rate B p < 1 := by
    have hpos : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    unfold rate; rw [div_lt_one hpos]
    exact_mod_cast (show (B p).card < p by omega)

  have factor_ge_one {B : ℕ → Finset ℕ} {p : ℕ} (hp : 5 ≤ p) (hc : (B p).card ≤ 4) :
      1 ≤ factor B p := by
    unfold factor; rw [one_le_div (sub_pos.mpr (rate_lt_one hp hc))]
    linarith [rate_nonneg B p]

  have band_lower {j p : ℕ} (hj : 2 ≤ j) (hp : p ∈ band j) : 5 ≤ p := by
    have h := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have ht : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
    omega

  have factor_upper {j p : ℕ} {B : ℕ → Finset ℕ}
      (hj : 2 ≤ j) (hp : p ∈ band j) (hc : (B p).card ≤ 4) :
      factor B p ≤ 1+16/((2:ℝ)^j-3) := by
    have h5 := band_lower hj hp
    have hr := rate_lt_one h5 hc
    have hnonneg := rate_nonneg B p
    have hD : (4:ℝ) ≤ 2^j := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj)
    have hp' : (2:ℝ)^j+1 ≤ p := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hD' : 0 < (2:ℝ)^j-3 := by linarith
    have hrate : rate B p*((2:ℝ)^j+1) ≤ 4 := calc
      _ ≤ rate B p*p := mul_le_mul_of_nonneg_left hp' hnonneg
      _ = (B p).card := div_mul_cancel₀ _ (by linarith : (p:ℝ) ≠ 0)
      _ ≤ 4 := by exact_mod_cast hc
    unfold factor; rw [ div_le_iff₀ (by linarith : 0 < 1-rate B p)]
    field_simp
    nlinarith only [hrate]

  have weight_bound_small (j : ℕ) (hj : 2 ≤ j) (hj' : j < 9) :
      (1+16/((2:ℝ)^j-3))^(band j).card ≤ (((j:ℝ)+2)/(j+1))^40 := by
    interval_cases j
    · rw [show (band 2).card=2 by decide +kernel]; norm_num
    · rw [show (band 3).card=2 by decide +kernel]; norm_num
    · rw [show (band 4).card=5 by decide +kernel]; norm_num
    · rw [show (band 5).card=7 by decide +kernel]; norm_num
    · rw [show (band 6).card=13 by decide +kernel]; norm_num
    · rw [show (band 7).card=23 by decide +kernel]; norm_num
    · rw [show (band 8).card=43 by decide +kernel]; norm_num

  /- The cost of all primes in a dyadic band fits the change in the
  discrepancy budget between successive levels. -/
  have weight_bound_large (j : ℕ) (hj : 9 ≤ j) :
      (1+16/((2:ℝ)^j-3))^(band j).card ≤ (((j:ℝ)+2)/(j+1))^40 := by
    let D := (2:ℝ)^j
    have h9 : (9:ℝ) ≤ j := by exact_mod_cast hj
    have hD : (512:ℝ) ≤ D := by
      dsimp [D]
      exact_mod_cast (show 512 ≤ (2:ℕ)^j from Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj)
    have hD' : 0 < D-3 := by linarith
    let m := (band j).card
    have hcard : (j:ℝ)*m ≤ 2*D := by
      dsimp [m,D,band]; exact_mod_cast dyadic_prime_count j
    have hratio : (m:ℝ)*(16/(D-3)) ≤ 40*(1-(((j:ℝ)+2)/(j+1))⁻¹) := by
      rw [show 1-(((j:ℝ)+2)/(j+1))⁻¹ = 1/((j:ℝ)+2) by rw [inv_div]; field_simp; ring]
      have hpos : (0:ℝ) < j := by linarith
      apply le_of_mul_le_mul_left _ hpos
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (j:ℝ)+2),
        mul_nonneg (sub_nonneg.mpr h9) (by linarith : 0 ≤ D-15), hD, h9]
    have hx : 0 < 1+16/(D-3) := by positivity
    have hy : 0 < ((j:ℝ)+2)/(j+1) := by positivity
    apply (Real.log_le_log_iff (pow_pos hx m) (pow_pos hy 40)).mp
    rw [Real.log_pow,Real.log_pow]
    push_cast
    apply le_trans _ (hratio.trans (mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hy) (by norm_num)))
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hx]) (by positivity)

  have band_weight (B : ℕ → Finset ℕ) (j : ℕ) (hj : 2 ≤ j)
      (hc : ∀ p ∈ band j, (B p).card ≤ 4) :
      (∏ p ∈ band j, factor B p) ≤ (((j:ℝ)+2)/(j+1))^40 := by
    have h := Finset.prod_le_prod
      (s := band j) (f := factor B) (g := fun _ => 1+16/((2:ℝ)^j-3))
      (fun p hp => zero_le_one.trans (factor_ge_one (band_lower hj hp) (hc p hp)))
      (fun p hp => factor_upper hj hp (hc p hp))
    rw [prod_const] at h
    rcases lt_or_ge j 9 with hl|hl
    · exact h.trans (weight_bound_small j hj hl)
    · exact h.trans (weight_bound_large j hl)

  have density_pos {B : ℕ → Finset ℕ} {P : Finset ℕ}
      (h : ∀ p ∈ P, 5 ≤ p ∧ (B p).card ≤ 4) : 0 < density B P :=
    Finset.prod_pos fun p hp => sub_pos.mpr (rate_lt_one (h p hp).1 (h p hp).2)

  have prefix_ok {j p : ℕ} (hp : p ∈ primesTo j) : p.Prime ∧ 5 ≤ p := by
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    exact ⟨hp,(mem_Ioc.mp h).1⟩

  have by_band (B : ℕ → Finset ℕ)
      (hgood : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4 ∧ ∀ b ∈ B p, b < p)
      (j : ℕ) (hj : 2 ≤ j)
      (hprev : ∀ (A : Finset ℕ) (Y : ℝ) (N : ℕ), 2^N ≤ Y → Uniform A (primesTo j) Y →
        |((sift B A (primesTo j)).card : ℝ) - Y * density B (primesTo j)| ≤
          budget j N * Y * density B (primesTo j))
      (T : Finset ℕ) (hT : T ⊆ band j) (A : Finset ℕ) (Y : ℝ) (N : ℕ)
      (hN : 2^N ≤ Y) (hd : Uniform A (primesTo j ∪ T) Y) :
      |((sift B A (primesTo j ∪ T)).card : ℝ) - Y * density B (primesTo j ∪ T)| ≤
        (budget j N * ∏ p ∈ T, factor B p) * Y * density B (primesTo j ∪ T) := by
    induction T using Finset.induction_on generalizing A Y N with
    | empty => simpa using hprev A Y N hN (by simpa using hd)
    | @insert p T hp ih =>
      obtain ⟨hpb,hT'⟩ := insert_subset_iff.mp hT
      have h5 := band_lower hj hpb
      obtain ⟨hrange,hprime⟩ := mem_filter.mp hpb
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hrange
      obtain ⟨hcard,hres⟩ := hgood p hprime h5
      let P := primesTo j ∪ T
      have hnot : p ∉ P := by
        intro hmem
        obtain h|h := mem_union.mp hmem
        · exact (Nat.not_le_of_gt hlo) (mem_Ioc.mp (mem_filter.mp h).1).2
        · exact hp h
      have hP (q : ℕ) (hq : q ∈ P) : 5 ≤ q ∧ (B q).card ≤ 4 := by
        obtain h|h := mem_union.mp hq
        · obtain ⟨hpr,h5q⟩ := prefix_ok h
          exact ⟨h5q,(hgood q hpr h5q).1⟩
        · have hq' := hT' h
          exact ⟨band_lower hj hq',(hgood q (mem_filter.mp hq').2 (band_lower hj hq')).1⟩
      let W := ∏ q ∈ T, factor B q
      have hw : 1 ≤ W := Finset.one_le_prod fun q hq =>
        factor_ge_one (band_lower hj (hT' hq)) (hgood q (mem_filter.mp (hT' hq)).2
          (band_lower hj (hT' hq))).1
      have hy : 0 < Y := lt_of_lt_of_le (by positivity) hN
      have hv := density_pos hP
      have hbudget := budget_pos j N
      have hem : 0 ≤ budget j N * W := mul_nonneg hbudget.le (by linarith)
      rw [union_insert] at hd ⊢
      have hprev' := ih hT' A Y N hN (uniform_mono hd (subset_insert p P))
      have hden : density B (insert p P) = (1-rate B p)*density B P := prod_insert hnot
      rw [prod_insert hp, mul_comm (factor B p), ← mul_assoc (budget j N), hden]
      let F (b : ℕ) : ℝ := (sift B (A.filter (fun x => x%p=b)) P).card
      apply error_step (rate_nonneg B p) (rate_lt_one h5 hcard) hv.le hy.le hem hprev'
        (split_count B A P p) (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      rcases le_total (N+1) (37*(j+1)) with hshort|hlong
      · exact Or.inl (one_le_mul_of_one_le_of_one_le (budget_large hshort) hw)
      right
      apply fibers_error F p (density B P) (budget j N*W) Y
      intro b hb
      have hrs := uniform_restrict hd hnot (hres b hb)
      have hshift : (2:ℝ)^(N-(j+1)) ≤ Y/p := by
        apply (le_div_iff₀ (by exact_mod_cast hprime.pos : (0:ℝ) < p)).mpr
        have hp' : (p:ℝ) ≤ 2^(j+1) := by exact_mod_cast (by rw [pow_succ']; exact hhi : p ≤ 2^(j+1))
        calc
          _ ≤ (2:ℝ)^(N-(j+1)) * 2^(j+1) := by gcongr
          _ = 2^N := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          _ ≤ _ := hN
      have hc := ih hT' _ _ _ hshift hrs
      apply hc.trans
      have hw' : 0 ≤ W := by linarith
      have he := mul_le_mul_of_nonneg_right (budget_restrict hlong) hw'
      rw [mul_assoc] at he
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) hv.le

  have next_primes (j : ℕ) (hj : 2 ≤ j) :
      primesTo (j+1) = primesTo j ∪ band j := by
    have hD : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
    unfold primesTo band
    rw [pow_succ', ← filter_union, Ioc_union_Ioc_eq_Ioc hD (by omega)]

  have band_cost (B : ℕ → Finset ℕ) (j N : ℕ) (hj : 2 ≤ j)
      (hc : ∀ p ∈ band j, (B p).card ≤ 4) :
      budget j N * (∏ p ∈ band j, factor B p) ≤ budget (j+1) N := by
    apply (mul_le_mul_of_nonneg_left (band_weight B j hj hc) (budget_pos j N).le).trans
    unfold budget
    rw [← mul_pow, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by congr 1; field_simp; ring)

  /- A lower and upper sieve for any choice of up to four forbidden residues
  at every prime from 5 through 2^j, uniformly over their positions. -/
  have discrepancy (B : ℕ → Finset ℕ)
      (hgood : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4 ∧ ∀ b ∈ B p, b < p)
      (j : ℕ) (hj : 2 ≤ j) (A : Finset ℕ) (Y : ℝ) (N : ℕ) (hN : 2^N ≤ Y)
      (hd : Uniform A (primesTo j) Y) :
      |((sift B A (primesTo j)).card : ℝ) - Y * density B (primesTo j)| ≤
        budget j N * Y * density B (primesTo j) := by
    induction j, hj using Nat.le_induction generalizing A Y N with
    | base =>
      have h := uniform_empty hd
      have hb := (budget_base N).trans (mul_le_mul_of_nonneg_left hN (budget_pos 2 N).le)
      rw [show primesTo 2=∅ by decide]
      simpa [sift,density] using (h.trans hb)
    | succ j hj ih =>
      have hc (p : ℕ) (hp : p ∈ band j) := (hgood p (mem_filter.mp hp).2 (band_lower hj hp)).1
      have hy : 0 < Y := lt_of_lt_of_le (by positivity) hN
      have hv : 0 < density B (primesTo (j+1)) := density_pos (fun p hp =>
        ⟨(prefix_ok hp).2,(hgood p (prefix_ok hp).1 (prefix_ok hp).2).1⟩)
      rw [next_primes j hj] at hd hv ⊢
      exact (by_band B hgood j hj ih (band j) (Subset.refl _) A Y N hN hd).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (band_cost B j N hj hc) hy.le) hv.le)

  /- A lower bound on the surviving proportion. This deliberately uses the
  same weights as the error estimate, so no prime number theorem is required. -/
  have density_lower (B : ℕ → Finset ℕ)
      (hc : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4) (j : ℕ) (hj : 2 ≤ j) :
      1 ≤ ((j:ℝ)+1)^40 * density B (primesTo j) := by
    induction j, hj using Nat.le_induction with
    | base => rw [show primesTo 2 = ∅ by decide]; norm_num [density]
    | succ j hj ih =>
      have hcard (p : ℕ) (hp : p ∈ band j) := hc p (mem_filter.mp hp).2 (band_lower hj hp)
      have hpos := density_pos (B := B) (P := primesTo j) (fun p hp =>
        ⟨(prefix_ok hp).2,hc p (prefix_ok hp).1 (prefix_ok hp).2⟩)
      have hpos' := density_pos (B := B) (P := band j) fun p hp => ⟨band_lower hj hp,hcard p hp⟩
      have hdis : Disjoint (primesTo j) (band j) := by
        apply disjoint_filter_filter
        exact Ioc_disjoint_Ioc_of_le le_rfl
      have hstep : 1 ≤ ((((j:ℝ)+2)/(j+1))^40) * density B (band j) := by
        apply le_trans _ (mul_le_mul_of_nonneg_right (band_weight B j hj hcard) hpos'.le)
        unfold density
        rw [← prod_mul_distrib]
        apply Finset.one_le_prod
        intro p hp
        unfold factor; rw [ div_mul_cancel₀ _ (sub_pos.mpr (rate_lt_one (band_lower hj hp) (hcard p hp))).ne']
        linarith [rate_nonneg B p]
      have h := one_le_mul_of_one_le_of_one_le ih hstep
      rw [next_primes j hj, show density B (primesTo j ∪ band j) =
        density B (primesTo j) * density B (band j) from prod_union hdis]
      apply h.trans
      push_cast
      apply le_of_eq
      rw [div_pow]
      field_simp
      ring

  /- With length at least 2^(38(j+1)−1), at least half the predicted
  population survives. In particular the sieve leaves at least 16 integers. -/
  have plentiful (B : ℕ → Finset ℕ)
      (hgood : ∀ p, p.Prime → 5 ≤ p → (B p).card ≤ 4 ∧ ∀ b ∈ B p, b < p)
      (j N : ℕ) (hj : 2 ≤ j) (hN : 38*(j+1) ≤ N+1) :
      let S := sift B (range (2^N)) (primesTo j)
      ((2:ℝ)^N * density B (primesTo j) ≤ 2*(S.card:ℝ)) ∧ 16 ≤ S.card := by
    intro S
    let V := density B (primesTo j)
    have hv : 0 < V := density_pos (fun p hp =>
      ⟨(prefix_ok hp).2,(hgood p (prefix_ok hp).1 (prefix_ok hp).2).1⟩)
    have hlen : (2:ℝ)^N ≤ ((2^N:ℕ):ℝ) := by simp
    have hd := discrepancy B hgood j hj _ _ N hlen (uniform_range _ _ fun p hp => (prefix_ok hp).1)
    push_cast at hd
    change |(S.card:ℝ)-2^N*V| ≤ budget j N * 2^N*V at hd
    have hbudget : budget j N ≤ 1/2 := by
      have hr : 37*((j:ℝ)+1)/(N+1) ≤ 37/38 := by
        have h : (38:ℝ)*(j+1) ≤ (N:ℝ)+1 := by exact_mod_cast hN
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact (pow_le_pow_left₀ (by positivity) hr 40).trans (by norm_num)
    have hhalf : (2:ℝ)^N * V ≤ 2*(S.card:ℝ) := by
      have hh := mul_le_mul_of_nonneg_right hbudget (show 0 ≤ (2:ℝ)^N * V by positivity)
      linarith [(abs_le.mp hd).1]
    refine ⟨hhalf,?_⟩
    have hsize : 32*((j:ℝ)+1)^40 ≤ (2:ℝ)^N := by
      have hj' : ((j:ℝ)+1)^2 ≤ 2^(j+2) := by
        clear hhalf hd hbudget hv V S hN
        induction j, hj using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
          rw [show k+1+2=k+2+1 by omega, pow_succ (2:ℝ) (k+2)]
          push_cast
          nlinarith
      calc
        _ = 32*(((j:ℝ)+1)^2)^20 := by rw [← pow_mul]
        _ ≤ 32*((2:ℝ)^(j+2))^20 := by gcongr
        _ = 2^(5+(j+2)*20) := by rw [pow_add (2:ℝ) 5, pow_mul (2:ℝ) (j+2)]; norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have hden : 1 ≤ ((j:ℝ)+1)^40 * V := density_lower B (fun p hp h5 => (hgood p hp h5).1) j hj
    have hs : (16:ℝ) ≤ S.card := by
      linarith [mul_le_mul_of_nonneg_right hsize hv.le]
    exact_mod_cast hs

  /- A forbidden split modulo p makes one of the two neighbors zero modulo p. -/
  let forbidden (n p : ℕ) : Finset ℕ :=
    (range p).filter fun a =>
      let x : ZMod p := a
      6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1

  have forbidden_ok (n p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
      (forbidden n p).card ≤ 4 ∧ ∀ b ∈ forbidden n p, b < p := by
    let inst : Fact p.Prime := ⟨hp⟩
    let S := {x : ZMod p | 6*x*((n : ZMod p)-3*x)=1 ∨ 6*x*((n : ZMod p)-3*x) = -1}.toFinset
    have hlt (b : ℕ) (hb : b ∈ forbidden n p) := mem_range.mp (mem_filter.mp hb).1
    refine ⟨le_trans (b := S.card) ?_ (bad_card h5 n),hlt⟩
    apply card_le_card_of_injOn (fun x : ℕ => (x : ZMod p))
    · intro b hb
      change (b : ZMod p) ∈ S
      simpa only [S,Set.mem_toFinset,Set.mem_ofPred_eq] using (mem_filter.mp hb).2
    · intro a ha b hb h
      exact ((ZMod.natCast_eq_natCast_iff a b p).mp h).eq_of_lt_of_lt (hlt a ha) (hlt b hb)

  have safe_split {n a j : ℕ} (ha : 0 < a) (hlt : 3*a < n)
      (hs : ∀ p ∈ primesTo j, a%p ∉ forbidden n p) :
      ∀ p, p.Prime → p ≤ 2^j → ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
    intro p hp hpz
    let inst : Fact p.Prime := ⟨hp⟩
    let v := 6*a*(n-3*a)
    have hv : 0 < v := Nat.mul_pos (by omega) (by omega)
    have safe : (v : ZMod p) ≠ 1 ∧ (v : ZMod p) ≠ -1 := by
      by_cases h5 : 5 ≤ p
      · have hmem : p ∈ primesTo j := mem_filter.mpr ⟨mem_Ioc.mpr ⟨h5,hpz⟩,hp⟩
        apply not_or.mp
        intro h
        apply hs p hmem
        apply mem_filter.mpr
        refine ⟨mem_range.mpr (Nat.mod_lt a hp.pos),?_⟩
        have hc : ((a%p : ℕ) : ZMod p) = (a : ZMod p) :=
          (ZMod.natCast_eq_natCast_iff' ..).mpr (Nat.mod_mod _ _)
        have he : (v : ZMod p) = 6*(a : ZMod p)*((n : ZMod p)-3*a) := by
          dsimp [v]; push_cast [Nat.cast_sub hlt.le]; rfl
        rw [he] at h
        simpa only [hc] using h
      · have hd : p ∣ 6 := by
          have hl := hp.two_le
          have hu : p ≤ 4 := by omega
          have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
          rcases show p = 2 ∨ p = 3 by omega with rfl|rfl <;> decide
        have hdiv : p ∣ v := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
        rw [(ZMod.natCast_eq_zero_iff ..).mpr hdiv]; simp
    change ¬ p ∣ v-1 ∧ ¬ p ∣ v+1
    constructor
    · intro h
      have he := (ZMod.natCast_eq_zero_iff _ p).mpr h
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_eq_zero] at he
      exact safe.1 he
    · intro h
      have he := (ZMod.natCast_eq_zero_iff _ p).mpr h
      rw [Nat.cast_add, Nat.cast_one] at he
      exact safe.2 (eq_neg_of_add_eq_zero_left he)

  let N := 38*(j+1)-1
  let S := sift (forbidden n) (range (2^N)) (primesTo j)
  have hc : 16 ≤ S.card := (plentiful (forbidden n) (forbidden_ok n) j N hj (by dsimp [N]; omega)).2
  have hspace : 4*2^N ≤ n := by
    rw [show 4*2^N = 2^(38*(j+1)+1) by
      rw [show 38*(j+1)+1=2+N by dsimp [N]; omega,pow_add]; rfl]
    exact hn
  refine ⟨S.erase 0,?_,?_⟩
  · by_cases hm : 0 ∈ S
    · rw [card_erase_of_mem hm]; omega
    · rw [erase_eq_of_notMem hm]; omega
  · intro a ha
    obtain ⟨h0,hmem⟩ := mem_erase.mp ha
    obtain ⟨hr,hs⟩ := mem_filter.mp hmem
    have hlt := mem_range.mp hr
    exact ⟨by omega, by omega, safe_split (by omega) (by omega) hs⟩

/-- A rough integer too small to accommodate K+1 large factors has at most
K prime factors, counted with their multiplicities. -/
private theorem rough_almost {z v K : ℕ} (hz : 0 < z) (hv : v ≠ 0)
    (hu : v < z^(K+1)) (hs : ∀ p, p.Prime → p ≤ z → ¬ p ∣ v) :
    Nat.IsAtMostAlmostPrime K v := by
  have pow_prod (l : List ℕ) (hl : ∀ p ∈ l, z ≤ p) : z^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hl p List.mem_cons_self) (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
  have hfact := pow_prod v.primeFactorsList (fun p hp => le_of_not_gt fun h =>
    hs p (Nat.prime_of_mem_primeFactorsList hp) h.le (Nat.dvd_of_mem_primeFactorsList hp))
  rw [Nat.prod_primeFactorsList hv] at hfact
  rw [Nat.IsAtMostAlmostPrime, ArithmeticFunction.cardFactors_apply]
  refine ⟨hv,?_⟩
  by_contra! h
  exact (Nat.not_le_of_gt hu) ((Nat.pow_le_pow_right hz h).trans hfact)

private theorem both_almost {z v K : ℕ} (hz : 0 < z) (hv : 2 ≤ v)
    (hu : v+1 < z^(K+1)) (hs : ∀ p, p.Prime → p ≤ z → ¬ p ∣ v-1 ∧ ¬ p ∣ v+1) :
    Nat.IsAtMostAlmostPrime K (v-1) ∧ Nat.IsAtMostAlmostPrime K (v+1) :=
  ⟨rough_almost hz (by omega) (by omega) (fun p hp h => (hs p hp h).1),
   rough_almost hz (by omega) hu (fun p hp h => (hs p hp h).2)⟩

private theorem wheel_splits (z n : ℕ)
    (hroom : 3 * primorial z * 15 < n) :
    ∃ A : Finset ℕ, 15 ≤ A.card ∧ ∀ a ∈ A, 0 < a ∧ 3*a < n ∧
      ∀ p, p.Prime → p ≤ z → ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
  let M := primorial z
  have hM : 0 < M := primorial_pos _
  change 3*M*15 < n at hroom
  let f (t : ℕ) := M*(t+1)
  have hinj : Function.Injective f := by
    intro x y h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hM h)
  refine ⟨(range 15).image f,by rw [card_image_of_injective _ hinj,card_range],?_⟩
  intro a ha
  obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
  have hlow : 0 < f t := Nat.mul_pos hM (Nat.succ_pos _)
  have hhigh : f t ≤ M*15 := Nat.mul_le_mul_left M (mem_range.mp ht)
  have hlt : 3*f t < n := by omega
  let v := 6*f t*(n-3*f t)
  have hv : 2 ≤ v := by
    exact le_trans (show 2 ≤ 6*f t by omega) (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨hlow,hlt,?_⟩
  intro p hp hpz
  have hdv : p ∣ v :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hp.dvd_primorial_iff.mpr hpz) _) _) _
  constructor
  · intro d
    have h := Nat.dvd_sub hdv d
    rw [show v - (v-1) = 1 by omega] at h
    exact hp.not_dvd_one h
  · intro d
    have h := Nat.dvd_sub d hdv
    rw [show v+1-v = 1 by omega] at h
    exact hp.not_dvd_one h

private theorem wheel_room (z n : ℕ) (hr : 2^(2*z+6) ≤ n) :
    3 * primorial z * 15 < n := by
  apply lt_of_lt_of_le _ hr
  have he : (2:ℕ)^(2*z+6)=4^z*64 := by rw [pow_add,pow_mul]; rfl
  rw [he]
  have hp := primorial_le_four_pow z
  have hpos := primorial_pos z
  omega

/-- For every input in Sun's range the simultaneous cutoff z is large
enough that z^48 exceeds n, including the finite range below the power sieve. -/
theorem uniform_cutoff (n : ℕ) (hn : 357 < n) :
    ∃ z : ℕ, 0 < z ∧ n < z^48 ∧ ∃ A : Finset ℕ, 15 ≤ A.card ∧ ∀ a ∈ A,
      0 < a ∧ 3*a < n ∧
      ∀ p, p.Prime → p ≤ z → ¬ p ∣ 6*a*(n-3*a)-1 ∧ ¬ p ∣ 6*a*(n-3*a)+1 := by
  have hn0 : n ≠ 0 := by omega
  by_cases h₁ : n < 2^24
  · exact ⟨3,by decide,h₁.trans_le (by decide),wheel_splits 3 n
      (lt_of_le_of_lt (by decide +kernel) hn)⟩
  by_cases h₂ : n < 2^146
  · exact ⟨9,by decide,h₂.trans_le (by decide),wheel_splits 9 n (wheel_room 9 n (le_of_not_gt h₁))⟩
  by_cases h₃ : n < 2^(2*144+6)
  · exact ⟨70,by decide,h₃.trans_le (by decide +kernel),wheel_splits 70 n (wheel_room 70 n (le_of_not_gt h₂))⟩
  let L := Nat.log 2 n
  by_cases h₄ : L < 343
  · have hmid := Nat.lt_pow_of_log_lt (by decide : 1 < 2) (show Nat.log 2 n < 343 from h₄)
    exact ⟨144,by decide,hmid.trans_le (by decide +kernel),wheel_splits 144 n
      (wheel_room 144 n (le_of_not_gt h₃))⟩
  let j := (L-1)/38-1
  have hj : 8 ≤ j := by dsimp [j]; omega
  have hscale : 2^(38*(j+1)+1) ≤ n := (Nat.le_log_iff_pow_le (by decide) hn0).mp
    (show 38*(j+1)+1 ≤ L by dsimp [j]; omega)
  have hu : n < (2^j)^48 := by
    have hnext : n < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) n
    rw [← pow_mul]
    exact hnext.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega))
  exact ⟨2^j,by positivity,hu,power_sieve n j (by omega) hscale⟩

/-- At least fifteen positive splits have both neighbors with at most
95 prime factors each, counted with multiplicity. -/
theorem almost_splits (n : ℕ) (hn : 357 < n) :
    ∃ A : Finset ℕ, 15 ≤ A.card ∧ ∀ a ∈ A, 0 < a ∧ 3*a < n ∧
      Nat.IsAtMostAlmostPrime 95 (6*a*(n-3*a)-1) ∧
      Nat.IsAtMostAlmostPrime 95 (6*a*(n-3*a)+1) := by
  obtain ⟨z,hz,hbound,A,hcard,hA⟩ := uniform_cutoff n hn
  have hu : n^2 < z^(95+1) := by
    rw [show 95+1=48*2 by decide,pow_mul]
    exact Nat.pow_lt_pow_left hbound (by decide)
  refine ⟨A,hcard,?_⟩
  intro a ha
  obtain ⟨h0,hlt,hs⟩ := hA a ha
  let b := n-3*a
  have hb : 0 < b := by dsimp [b]; omega
  have he : n=3*a+b := by dsimp [b]; omega
  have hv : 2 ≤ 6*a*b := le_trans (show 2 ≤ 6*a by omega) (Nat.le_mul_of_pos_right _ hb)
  have hsize : 6*a*b+1 < n^2 := by rw [he]; nlinarith
  exact ⟨h0,hlt,both_almost hz hv (hsize.trans hu) hs⟩

end PowerSieve

/-- The remaining nonmultiples of three, after removing the initial interval
and the twelve disjoint divisor families. Membership is decoded by a remainder. -/
def H1 : Prop :=
  let L : ℕ := 2375314713970007959756383472299865270890012548416000000
  let T : Finset ℕ := {4169, 25325, 47859, 51760, 69531, 72160, 82970, 83666, 85433, 90349, 97404, 98315}
  ∀ n : ℕ, 100000300 < n → ¬ 3 ∣ n →
    (let d := n % (9*L)
     ¬ ∃ t ∈ T, d ∣ L ∧ n = 9*L*(t^2*(L/d))+d) →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime

/-- Remaining multiples of 3. The inequality excludes precisely the sums whose
factor pair is supplied by the fixed product in `certified_family`. -/
def H2 : Prop :=
  ∀ k : ℕ, 100000000 < 3 * k → (∀ t : ℕ, t ^ 2 + 4 * 11133551032220629355453523124015877441589896948887828374553288496100 ≠ k ^ 2) →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a + b ∧ (18 * a * b + 1).Prime ∧
      (18 * a * b - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a219842_R1.H4 := by
  intro hother hrest n _ hn
  by_cases hd : 3 ∣ n
  · obtain ⟨k, rfl⟩ := hd
    have normalized : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a + b ∧
        (18 * a * b + 1).Prime ∧ (18 * a * b - 1).Prime := by
      by_cases h : ∃ t : ℕ, t ^ 2 + 4 * 11133551032220629355453523124015877441589896948887828374553288496100 = k ^ 2
      · obtain ⟨t, ht⟩ := h
        obtain ⟨a, b, ha, hb, hs, hm⟩ := split_of_discriminant (by decide) ht
        exact ⟨a, b, ha, hb, hs, (from_product hm).2⟩
      · exact hrest k hn (by simpa using h)
    obtain ⟨a, b, ha, hb, hk, hp, hm⟩ := normalized
    have he : 2 * (3 * a) * (3 * b) = 18 * a * b := by ring
    exact ⟨3 * a, 3 * b, by omega, by omega, by omega, he.symm ▸ hp, he.symm ▸ hm⟩
  · have hw : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n=3*a+b ∧ (6*a*b+1).Prime ∧ (6*a*b-1).Prime := by
      by_cases hsmall : n ≤ 100000300
      · exact NonmultipleCertificates.window n hn hsmall hd
      let L : ℕ := 2375314713970007959756383472299865270890012548416000000
      let T : Finset ℕ := {4169, 25325, 47859, 51760, 69531, 72160, 82970, 83666, 85433, 90349, 97404, 98315}
      let d := n % (9*L)
      by_cases hmem : ∃ t ∈ T, d ∣ L ∧ n=9*L*(t^2*(L/d))+d
      · obtain ⟨t,ht,hdiv,heq⟩ := hmem
        exact decoded_witness (L := L) (t := t) (d := d) (by decide) hdiv heq
          (NonmultipleCertificates.pairs_prime t ht)
      · exact hother n (by omega) hd hmem
    obtain ⟨a,b,ha,hb,hs,hp,hm⟩ := hw
    have he : 2 * (3 * a) * b = 6 * a * b := by ring
    exact ⟨3 * a, b, by omega, hb, hs, he.symm ▸ hp, he.symm ▸ hm⟩

end OMA.R_oeis_a219842_R1_H4_R1
