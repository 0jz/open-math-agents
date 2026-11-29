import OMAStatements.S_oeis_a047802

-- Reduction oeis-a047802.R1 of OEIS A047802.
-- Credit: @marbin2050

/-!
The prime-exponent ordering of the minimum is the normal form in equation (4) of
Erdős, "On abundant-like numbers" (1974), https://doi.org/10.4153/CMB-1974-108-5.
The observation is also recorded by Jianing Song in the OEIS A047802 entry (2021).
The helpers below formalize that ordering for the registered least abundant number.

Every prime cube divisor forces the cube of the smallest allowed prime. The two
remaining hypotheses exclude exponent at least four, and exclude exponent exactly
three away from the exceptional index one. Neither hypothesis asserts cubefreeness.
-/

namespace OMA.R_oeis_a047802_R1

open OMA.S_oeis_a047802

lemma exists_prime_reciprocal_sum_avoiding (B : Finset ℕ) (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ∉ B) ∧ C < ∑ p ∈ S, (1 : ℝ) / p := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ,
      C + B.card < ∑ p ∈ T, Set.indicator {p : ℕ | p.Prime} (fun p => (1 : ℝ) / p) p := by
    by_contra! h
    exact not_summable_one_div_on_primes (summable_of_sum_le
      (fun p => Set.indicator_nonneg (fun p _ => by positivity) p) h)
  let U : Finset ℕ := T.filter Nat.Prime
  have hUprime : ∀ p ∈ U, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hUsum : C + B.card < ∑ p ∈ U, (1 : ℝ) / p := by
    simpa [U, Finset.sum_filter, Set.indicator_apply] using hT
  let S := U.filter (fun p => p ∉ B)
  let D := U.filter (fun p => p ∈ B)
  have hDsub : D ⊆ B := fun p hp => (Finset.mem_filter.mp hp).2
  have hDle : (∑ p ∈ D, (1 : ℝ) / p) ≤ B.card := by
    calc
      _ ≤ ∑ p ∈ D, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp := hUprime p (Finset.mem_filter.mp hp).1
        have hpge : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
        simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hpge
      _ = D.card := by simp
      _ ≤ B.card := by exact_mod_cast Finset.card_le_card hDsub
  have hsplit : (∑ p ∈ D, (1 : ℝ) / p) + (∑ p ∈ S, (1 : ℝ) / p) =
      ∑ p ∈ U, (1 : ℝ) / p :=
    Finset.sum_filter_add_sum_filter_not U (fun p => p ∈ B) (fun p => (1 : ℝ) / p)
  refine ⟨S, ?_, by linarith⟩
  intro p hp
  exact ⟨hUprime p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩

lemma abundant_prod_of_large_reciprocal_sum (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (hsum : 2 < ∑ p ∈ S, (1 : ℝ) / p) :
    0 < ∏ p ∈ S, p ∧ 2 * (∏ p ∈ S, p) < ArithmeticFunction.sigma 1 (∏ p ∈ S, p) := by
  let N := ∏ p ∈ S, p
  have hNpos : 0 < N := Finset.prod_pos (fun p hp => (hprime p hp).pos)
  have hdiv : ∀ p ∈ S, p ∣ N := fun p hp => Finset.dvd_prod_of_mem id hp
  have hsub : S ⊆ N.divisors := by
    intro p hp
    exact Nat.mem_divisors.mpr ⟨hdiv p hp, ne_of_gt hNpos⟩
  have hbound : (∑ p ∈ S, N / p) ≤ ArithmeticFunction.sigma 1 N := by
    rw [ArithmeticFunction.sigma_eq_sum_div 1 N]
    simp only [pow_one]
    exact Finset.sum_le_sum_of_subset hsub
  have hcastsum : ((∑ p ∈ S, N / p : ℕ) : ℝ) =
      (N : ℝ) * (∑ p ∈ S, (1 : ℝ) / p) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.cast_div_charZero (hdiv p hp)]
    ring
  have hboundReal : (N : ℝ) * (∑ p ∈ S, (1 : ℝ) / p) ≤ ArithmeticFunction.sigma 1 N := by
    rw [← hcastsum]
    exact_mod_cast hbound
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hlarge : (2 : ℝ) * N < (N : ℝ) * (∑ p ∈ S, (1 : ℝ) / p) := by
    simpa only [mul_comm (N : ℝ) 2] using mul_lt_mul_of_pos_left hsum hNreal
  have habundant : 2 * N < ArithmeticFunction.sigma 1 N := by
    exact_mod_cast lt_of_lt_of_le hlarge hboundReal
  exact ⟨hNpos, habundant⟩

theorem exists_abundant_avoiding (n : ℕ) :
    ∃ x : ℕ, 0 < x ∧ 2 * x < ArithmeticFunction.sigma 1 x ∧
      ∀ k < n, ¬Nat.nth Nat.Prime k ∣ x := by
  classical
  let B := (Finset.range n).image (Nat.nth Nat.Prime)
  obtain ⟨S, hS, hsum⟩ := exists_prime_reciprocal_sum_avoiding B 2
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  obtain ⟨hpos, habundant⟩ := abundant_prod_of_large_reciprocal_sum S hprime hsum
  refine ⟨∏ p ∈ S, p, hpos, habundant, ?_⟩
  intro k hk hdiv
  have hkprime : (Nat.nth Nat.Prime k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  obtain ⟨p, hp, hkp⟩ := (hkprime.prime.dvd_finsetProd_iff id).mp hdiv
  have heq := (Nat.prime_dvd_prime_iff_eq hkprime (hprime p hp)).mp hkp
  apply (hS p hp).2
  rw [← heq]
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩

theorem a_spec (n : ℕ) :
    0 < OMA.S_oeis_a047802.a n ∧
      2 * OMA.S_oeis_a047802.a n < ArithmeticFunction.sigma 1 (OMA.S_oeis_a047802.a n) ∧
      ∀ k < n, ¬Nat.nth Nat.Prime k ∣ OMA.S_oeis_a047802.a n := by
  exact Nat.sInf_mem (exists_abundant_avoiding n)

theorem a_minimal (n x : ℕ) (hx : 0 < x) (ha : 2 * x < ArithmeticFunction.sigma 1 x)
    (havoid : ∀ k < n, ¬Nat.nth Nat.Prime k ∣ x) : OMA.S_oeis_a047802.a n ≤ x := by
  exact Nat.sInf_le ⟨hx, ha, havoid⟩

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ (a + 1)) =
      p * ArithmeticFunction.sigma 1 (p ^ a) + 1 := by
  simp only [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rw [Finset.sum_range_succ']
  simp [pow_succ', Finset.mul_sum, add_comm]

lemma sigma_prime_pow_mono {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (hab : a ≤ b) :
    p * ArithmeticFunction.sigma 1 (p ^ a) ≤
      q * ArithmeticFunction.sigma 1 (q ^ b) := by
  apply Nat.mul_le_mul hpq
  simp only [ArithmeticFunction.sigma_one_apply_prime_pow hp, ArithmeticFunction.sigma_one_apply_prime_pow hq]
  calc
    (∑ i ∈ Finset.range (a + 1), p ^ i) ≤ ∑ i ∈ Finset.range (a + 1), q ^ i := by
      apply Finset.sum_le_sum
      intro i _
      exact Nat.pow_le_pow_left hpq i
    _ ≤ ∑ i ∈ Finset.range (b + 1), q ^ i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

lemma sigma_transfer {p q c a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hab : a ≤ b) (hcp : c.Coprime p) (hcq : c.Coprime q) :
    p * ArithmeticFunction.sigma 1 (c * p ^ a * q ^ (b + 1)) ≤
      q * ArithmeticFunction.sigma 1 (c * p ^ (a + 1) * q ^ b) := by
  have hpqc : p.Coprime q := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h
    omega)
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((hcq.mul_left (hpqc.pow_left a)).pow_right (b + 1)),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcp.pow_right a),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((hcq.mul_left (hpqc.pow_left (a + 1))).pow_right b),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcp.pow_right (a + 1)),
    sigma_prime_pow_succ hp, sigma_prime_pow_succ hq]
  have h := sigma_prime_pow_mono hp hq hpq.le hab
  nlinarith [Nat.mul_le_mul_left (ArithmeticFunction.sigma 1 c) h]

lemma transfer_abundant {p q c a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hab : a ≤ b) (hcp : c.Coprime p) (hcq : c.Coprime q)
    (hσ : 2 * (c * p ^ a * q ^ (b + 1)) <
      ArithmeticFunction.sigma 1 (c * p ^ a * q ^ (b + 1))) :
    2 * (c * p ^ (a + 1) * q ^ b) <
      ArithmeticFunction.sigma 1 (c * p ^ (a + 1) * q ^ b) := by
  have hscale : (c * p ^ (a + 1) * q ^ b) * q = (c * p ^ a * q ^ (b + 1)) * p := by
    simp only [pow_succ]
    ring
  have h := sigma_transfer hp hq hpq hab hcp hcq
  have hstrict := Nat.mul_lt_mul_of_pos_left hσ hp.pos
  by_contra hc
  have hc' := Nat.mul_le_mul_left q (show ArithmeticFunction.sigma 1
    (c * p ^ (a + 1) * q ^ b) ≤ 2 * (c * p ^ (a + 1) * q ^ b) by omega)
  nlinarith

/-- In a least positive abundant number whose prime divisors lie in `S`, every allowed
smaller prime has at least the exponent of any larger prime. Missing primes have exponent zero. -/
theorem exponents_ordered (S : Set ℕ) (m : ℕ) (hm : 0 < m)
    (hσ : 2 * m < ArithmeticFunction.sigma 1 m)
    (hS : ∀ r : ℕ, r.Prime → r ∣ m → r ∈ S)
    (hmin : ∀ u : ℕ, 0 < u → 2 * u < ArithmeticFunction.sigma 1 u →
      (∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) → m ≤ u)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hpS : p ∈ S) :
    m.factorization q ≤ m.factorization p := by
  by_contra horder
  let a := m.factorization p
  let b := m.factorization q - 1
  let u := ordCompl[p] m
  let c := ordCompl[q] u
  have hu : 0 < u := Nat.ordCompl_pos p hm.ne'
  have hc : 0 < c := Nat.ordCompl_pos q hu.ne'
  have hb : m.factorization q = b + 1 := by dsimp [b]; omega
  have huq : u.factorization q = m.factorization q := by
    dsimp [u]
    rw [Nat.factorization_ordCompl]
    exact Finsupp.erase_ne (by omega)
  have hmu : p ^ a * u = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have huc : q ^ (b + 1) * c = u := by
    simpa only [c, huq, hb] using Nat.ordProj_mul_ordCompl_eq_self u q
  have hmprod : c * p ^ a * q ^ (b + 1) = m := by
    rw [← hmu, ← huc]
    ring
  have hcp : c.Coprime p :=
    (Nat.Coprime.of_dvd_right (Nat.ordCompl_dvd u q) (Nat.coprime_ordCompl hp hm.ne')).symm
  have hcq : c.Coprime q := (Nat.coprime_ordCompl hq hu.ne').symm
  let v := c * p ^ (a + 1) * q ^ b
  have hv : 0 < v := Nat.mul_pos (Nat.mul_pos hc (pow_pos hp.pos _)) (pow_pos hq.pos _)
  have hscale : v * q = m * p := by
    rw [← hmprod]
    dsimp [v]
    simp only [pow_succ]
    ring
  have hvσ : 2 * v < ArithmeticFunction.sigma 1 v := by
    apply transfer_abundant hp hq hpq (by dsimp [a, b]; omega) hcp hcq
    rwa [hmprod]
  have hvS : ∀ r : ℕ, r.Prime → r ∣ v → r ∈ S := by
    intro r hr hrv
    have hrd : r ∣ m * p := by rw [← hscale]; exact dvd_mul_of_dvd_left hrv q
    rcases hr.dvd_mul.mp hrd with hrm | hrp
    · exact hS r hr hrm
    · have heq := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
      simpa only [heq] using hpS
  have hle := hmin v hv hvσ hvS
  nlinarith [Nat.mul_le_mul_right q hle]

/-- If any prime cube divides the minimizer, so does the cube of its smallest allowed prime. -/
theorem smallest_prime_cube (S : Set ℕ) (m r : ℕ) (hm : 0 < m)
    (hσ : 2 * m < ArithmeticFunction.sigma 1 m)
    (hS : ∀ p : ℕ, p.Prime → p ∣ m → p ∈ S)
    (hmin : ∀ u : ℕ, 0 < u → 2 * u < ArithmeticFunction.sigma 1 u →
      (∀ p : ℕ, p.Prime → p ∣ u → p ∈ S) → m ≤ u)
    (hr : r.Prime) (hrS : r ∈ S) (hsmall : ∀ p : ℕ, p.Prime → p ∈ S → r ≤ p)
    {p : ℕ} (hp : p.Prime) (hp3 : p ^ 3 ∣ m) : r ^ 3 ∣ m := by
  have hpdiv : p ∣ m := dvd_trans (dvd_pow_self p (by decide : 3 ≠ 0)) hp3
  have hrp := hsmall p hp (hS p hp hpdiv)
  rcases hrp.eq_or_lt with heq | hlt
  · simpa only [heq] using hp3
  · apply (hr.pow_dvd_iff_le_factorization hm.ne').mpr
    exact ((hp.pow_dvd_iff_le_factorization hm.ne').mp hp3).trans
      (exponents_ordered S m hm hσ hS hmin hr hp hlt hrS)

lemma avoids_iff_prime_divisors_ge (n m : ℕ) :
    (∀ k < n, ¬ Nat.nth Nat.Prime k ∣ m) ↔
      ∀ r : ℕ, r.Prime → r ∣ m → Nat.nth Nat.Prime n ≤ r := by
  constructor
  · intro h r hr hrd
    by_contra hlt
    have hindex : Nat.count Nat.Prime r < n := by
      apply (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
      simpa only [Nat.nth_count hr] using (show r < Nat.nth Nat.Prime n by omega)
    apply h _ hindex
    simpa only [Nat.nth_count hr] using hrd
  · intro h k hk hkd
    have hge := h _ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k) hkd
    change Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime k at hge
    have hlt := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hk
    change Nat.nth Nat.Prime k < Nat.nth Nat.Prime n at hlt
    omega

/-- The exact avoidance predicate used by OEIS A047802, assuming its positive minimizer. -/
theorem first_allowed_prime_cube (n m : ℕ) (hm : 0 < m)
    (hσ : 2 * m < ArithmeticFunction.sigma 1 m)
    (havoid : ∀ k < n, ¬ Nat.nth Nat.Prime k ∣ m)
    (hmin : ∀ u : ℕ, 0 < u → 2 * u < ArithmeticFunction.sigma 1 u →
      (∀ k < n, ¬ Nat.nth Nat.Prime k ∣ u) → m ≤ u)
    {p : ℕ} (hp : p.Prime) (hp3 : p ^ 3 ∣ m) : (Nat.nth Nat.Prime n) ^ 3 ∣ m := by
  apply smallest_prime_cube {r | Nat.nth Nat.Prime n ≤ r} m (Nat.nth Nat.Prime n) hm hσ
    ((avoids_iff_prime_divisors_ge n m).mp havoid)
    (fun u hu huσ huS => hmin u hu huσ ((avoids_iff_prime_divisors_ge n u).mpr huS))
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n)
    (by change Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime n; exact le_rfl)
    (fun _ _ hr => hr) hp hp3

/-- The smallest allowed prime never occurs to exponent four or higher. -/
def H1 : Prop := ∀ n : ℕ, ¬(Nat.nth Nat.Prime n) ^ 4 ∣ a n

/-- Away from index one, the smallest allowed prime does not occur to exponent three. -/
def H2 : Prop := ∀ n : ℕ, n ≠ 1 → (a n).factorization (Nat.nth Nat.Prime n) ≠ 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a047802.main := by
  intro h1 h2 n hn p hp hp3
  obtain ⟨hpos, hσ, havoid⟩ := a_spec n
  have hr : (Nat.nth Nat.Prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hcube := first_allowed_prime_cube n (a n) hpos hσ havoid (a_minimal n) hp hp3
  have hthree := (hr.pow_dvd_iff_le_factorization hpos.ne').mp hcube
  have hfour : ¬4 ≤ (a n).factorization (Nat.nth Nat.Prime n) := by
    intro h
    exact h1 n ((hr.pow_dvd_iff_le_factorization hpos.ne').mpr h)
  exact h2 n hn (by omega)

end OMA.R_oeis_a047802_R1
