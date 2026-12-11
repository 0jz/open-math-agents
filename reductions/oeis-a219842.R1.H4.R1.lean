import OMAReductions.R_oeis_a219842_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.ReduceModChar

-- Credit: @mattdax
/-!
# A structured family of multiples of three above 100 million

Let `u` be 1037 times the product of the primes through 79, and let `M = u²`.
The two primes `18M ± 1` work for every input `n = 3(a + b)` with `ab = M`.
Since `1037 = 17 · 61`, two prime exponents of M are four and the other twenty
are two. Thus M has `5² · 3²⁰` divisors. Exchanging complementary divisors is
the only duplication. The central pair `(u, u)` occurs once.

Lucas order certificates below establish both primalities by repeated squaring.
The cardinality proof counts the image of the divisor set without enumerating
its elements. For `n = 3k`, membership is equivalent to `t² + 4M = k²` for
some natural number `t`. The second hypothesis is restricted to the remaining
multiples of three. The first has the same statement as the proposed R2.H3.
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

/-- Tail inputs with nonzero residue modulo 3, oriented as in root reduction R2.H3. -/
def H1 : Prop :=
  ∀ n : ℕ, 100000000 < n → ¬ 3 ∣ n →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3 * a + b ∧ (6 * a * b + 1).Prime ∧
      (6 * a * b - 1).Prime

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
  · obtain ⟨a, b, ha, hb, hs, hp, hm⟩ := hother n hn hd
    have he : 2 * (3 * a) * b = 6 * a * b := by ring
    exact ⟨3 * a, b, by omega, hb, hs, he.symm ▸ hp, he.symm ▸ hm⟩

end OMA.R_oeis_a219842_R1_H4_R1
