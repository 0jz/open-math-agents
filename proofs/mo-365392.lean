import OMAStatements.S_mo_365392

open OMA.S_mo_365392

private lemma gapChain_props {a b : ℕ} {L : List ℕ} (h : GapChain a b L) :
    b = a + 2 * L.sum ∧ (∀ k ∈ L, 0 < k) ∧
      (1 ∈ L → ∃ p, a ≤ p ∧ p.Prime ∧ (p + 2).Prime) := by
  induction h with
  | single p hp ho =>
    exact ⟨by simp, fun k hk => by simp at hk, fun h1 => by simp at h1⟩
  | @step p q s k ks hp ho hk he hgap tail ih =>
    rcases ih with ⟨hs, hpos, h1⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.sum_cons]
      omega
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hk
      · exact hpos x hx
    · intro hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · refine ⟨p, le_rfl, hp, ?_⟩
        rw [← he]
        cases tail with
        | single _ hq _ => exact hq
        | step hq _ _ _ _ _ => exact hq
      · obtain ⟨r, hr, hrp, hrp2⟩ := h1 hmem
        exact ⟨r, by omega, hrp, hrp2⟩

private lemma gapWeight_ge {k : ℕ} (hk : 1 ≤ k) : k + 1 ≤ gapWeight k := by
  unfold gapWeight
  have h := Nat.add_two_le_nth_prime (k - 1)
  omega

private lemma gapWeight_ge_three {k : ℕ} (hk : 2 ≤ k) : 3 ≤ gapWeight k :=
  (by omega : 3 ≤ k + 1).trans (gapWeight_ge (by omega))

private lemma gapWeight_ge_add_two {k : ℕ} (hk : 3 ≤ k) : k + 2 ≤ gapWeight k := by
  unfold gapWeight
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).add_le_nat (k - 3) 2
  rw [Nat.nth_prime_two_eq_five] at h
  have hk1 : k - 1 = (k - 3) + 2 := by omega
  rw [hk1]
  exact (by omega : k + 2 ≤ 5 + (k - 3)).trans (by simpa [add_comm] using h)

private lemma two_mul_le_two_pow : ∀ c : ℕ, 1 ≤ c → 2 * c ≤ 2 ^ c
  | 0, hc => by omega
  | 1, _ => by norm_num
  | c + 2, _ => by
    have ih := two_mul_le_two_pow (c + 1) (by omega)
    have h2 : 2 ≤ 2 ^ (c + 1) := Nat.le_self_pow (by omega) 2
    rw [pow_succ']
    omega

private lemma two_mul_lt_two_pow : ∀ c : ℕ, 3 ≤ c → 2 * c < 2 ^ c
  | 3, _ => by norm_num
  | c + 4, _ => by
    have ih := two_mul_lt_two_pow (c + 3) (by omega)
    have h2 : 2 < 2 ^ (c + 3) := by
      have : 2 ^ 3 ≤ 2 ^ (c + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [pow_succ']
    omega

private lemma sum_ge_two_mul_length : ∀ (L : List ℕ), (∀ k ∈ L, 2 ≤ k) → 2 * L.length ≤ L.sum
  | [], _ => by simp
  | a :: rest, hmem => by
    have ha : 2 ≤ a := hmem a (by simp)
    have ih := sum_ge_two_mul_length rest (fun x hx => hmem x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma prod_ge_two_mul_sum_add_one : ∀ (L : List ℕ),
    2 ≤ L.length → (∀ k ∈ L, 2 ≤ k) →
    2 * L.sum + 1 ≤ (L.map gapWeight).prod
  | [], hlen, _ => by simp at hlen
  | [_], hlen, _ => by simp at hlen
  | [a, b], _, hmem => by
    have ha : 2 ≤ a := hmem a (by simp)
    have hb : 2 ≤ b := hmem b (by simp)
    have hga : a + 1 ≤ gapWeight a := gapWeight_ge (by omega)
    have hgb : b + 1 ≤ gapWeight b := gapWeight_ge (by omega)
    simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    nlinarith
  | a :: b :: c :: rest, _, hmem => by
    have ha : 2 ≤ a := hmem a (by simp)
    have hga : a + 1 ≤ gapWeight a := gapWeight_ge (by omega)
    have ih := prod_ge_two_mul_sum_add_one (b :: c :: rest) (by simp)
      (fun x hx => hmem x (by simp [hx]))
    have hpos : 2 ≤ ((b :: c :: rest).map gapWeight).prod := by
      have hs : 4 ≤ (b :: c :: rest).sum := by
        have := sum_ge_two_mul_length (b :: c :: rest) (fun x hx => hmem x (by simp [hx]))
        simp only [List.length_cons] at this
        omega
      omega
    rw [List.sum_cons, List.map_cons, List.prod_cons]
    nlinarith

private lemma list_split_ones (L : List ℕ) :
    L.sum = L.count 1 + (L.filter (· != 1)).sum ∧
    (L.map gapWeight).prod = 2 ^ L.count 1 * ((L.filter (· != 1)).map gapWeight).prod := by
  induction L with
  | nil => simp
  | @cons a L ih =>
    rcases ih with ⟨ihs, ihp⟩
    by_cases ha : a = 1
    · subst ha
      have hg1 : gapWeight 1 = 2 := by simp [gapWeight, Nat.nth_prime_zero_eq_two]
      simp only [List.sum_cons, List.count_cons_self, List.filter_cons, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons, hg1, ihs, ihp]
      refine ⟨by omega, ?_⟩
      rw [pow_succ']
      ring
    · have hbne : (a != 1) = true := bne_iff_ne.mpr ha
      simp only [List.sum_cons, List.count_cons_of_ne ha, List.filter_cons, hbne, ↓reduceIte,
        List.map_cons, List.prod_cons, ihs, ihp]
      refine ⟨by omega, ?_⟩
      ring

private lemma fixedPoint_list_bound {L : List ℕ} (hpos : ∀ k ∈ L, 0 < k)
    (heq : (L.map gapWeight).prod = 2 * L.sum) :
    L.sum ≤ 3 ∧ 1 ∈ L := by
  obtain ⟨hsum, hprod⟩ := list_split_ones L
  set c := L.count 1
  set L' := L.filter (· != 1)
  have hL' : ∀ k ∈ L', 2 ≤ k := by
    intro k hk
    rw [List.mem_filter] at hk
    have hne : k ≠ 1 := bne_iff_ne.mp hk.2
    have hpk := hpos k hk.1
    omega
  rw [hsum, hprod] at heq
  have hc_mem : 1 ≤ c → 1 ∈ L := fun hc => List.count_pos_iff.mp hc
  rcases Nat.lt_trichotomy L'.length 1 with hlen0 | hlen1 | hlen2
  · have hnil : L' = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at heq hsum
    simp only [List.map_nil, List.prod_nil, mul_one, List.sum_nil, add_zero] at heq hsum
    rcases lt_or_ge c 3 with hc3 | hc3
    · interval_cases c
      · simp at heq
      · exact ⟨by omega, hc_mem (by omega)⟩
      · exact ⟨by omega, hc_mem (by omega)⟩
    · exact absurd heq (Nat.ne_of_gt (two_mul_lt_two_pow c hc3))
  · obtain ⟨k, hk_eq⟩ := List.length_eq_one_iff.mp hlen1
    have hk2 : 2 ≤ k := hL' k (by rw [hk_eq]; simp)
    rw [hk_eq] at heq hsum
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.sum_cons, List.sum_nil, add_zero] at heq hsum
    rcases Nat.lt_trichotomy c 1 with hc0 | hc1 | hc2
    · have hc0' : c = 0 := by omega
      rw [hc0'] at heq
      simp only [pow_zero, one_mul, zero_add] at heq
      have hpr : (gapWeight k).Prime := Nat.prime_nth_prime (k - 1)
      have h3 : 3 ≤ gapWeight k := gapWeight_ge_three hk2
      have hodd : gapWeight k % 2 = 1 := by
        rcases hpr.eq_two_or_odd with h2 | hodd
        · omega
        · exact hodd
      omega
    · rw [hc1] at heq hsum
      simp only [pow_one] at heq
      have hgk : gapWeight k = k + 1 := by omega
      by_cases hk3 : 3 ≤ k
      · have := gapWeight_ge_add_two hk3
        omega
      · exact ⟨by omega, hc_mem (by omega)⟩
    · have h2c : 2 * c ≤ 2 ^ c := two_mul_le_two_pow c (by omega)
      have h4c : 4 ≤ 2 ^ c := by
        have : 2 ^ 2 ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) hc2
        omega
      have hgk : k + 1 ≤ gapWeight k := gapWeight_ge (by omega)
      nlinarith
  · have hP' : 2 * L'.sum + 1 ≤ (L'.map gapWeight).prod :=
      prod_ge_two_mul_sum_add_one L' hlen2 hL'
    have hS' : 4 ≤ L'.sum := by
      have := sum_ge_two_mul_length L' hL'
      omega
    rcases Nat.eq_zero_or_pos c with hc0 | hcpos
    · rw [hc0] at heq
      simp only [pow_zero, one_mul, zero_add] at heq
      omega
    · have h2c : 2 * c ≤ 2 ^ c := two_mul_le_two_pow c hcpos
      have h2le : 2 ≤ 2 ^ c := by omega
      nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_365392.main := by
  constructor
  · intro hfixed N
    obtain ⟨n, hn, h4, _, r, L, hr, hchain, hprod⟩ := hfixed (N + 3)
    obtain ⟨hend, hpos, htwin⟩ := gapChain_props hchain
    have hr0 : 0 < r := hr.1.1
    have hrn : r ≤ n := by
      have hp1 : (n - r).Prime := hr.1.2.1
      by_contra hlt
      have hsub : n - r = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hsub] at hp1
      exact Nat.not_prime_zero hp1
    have hsum_eq : L.sum = r := by omega
    rw [← hsum_eq] at hprod
    obtain ⟨hsum_le, h1⟩ := fixedPoint_list_bound hpos hprod
    obtain ⟨p, hp_le, hp, hp2⟩ := htwin h1
    exact ⟨p, by omega, hp, hp2⟩
  · intro htwin N
    obtain ⟨p, hpN, hp, hp2⟩ := htwin (max N 3)
    have hp3 : 3 ≤ p := le_trans (le_max_right N 3) hpN
    have hn_even : 2 ∣ p + 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · omega
    have hn_not_prime : ¬ (p + 1).Prime := by
      intro hpr
      rcases hpr.eq_two_or_odd with h2 | hodd
      · omega
      · omega
    refine ⟨p + 1, by omega, by omega, hn_not_prime, 1, [1], ?_, ?_, ?_⟩
    · refine ⟨⟨by omega, by simpa using hp, hp2⟩, fun s hs => hs.1⟩
    · refine GapChain.step hp hp3 (by omega) (by omega) ?_ (GapChain.single (p + 2) hp2 (by omega))
      intro j hj1 hj2
      have : j = p + 1 := by omega
      rw [this]
      exact hn_not_prime
    · simp [gapWeight, Nat.nth_prime_zero_eq_two]
