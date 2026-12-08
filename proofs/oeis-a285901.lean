import OMAStatements.S_oeis_a285901
import Mathlib

open OMA.S_oeis_a285901

lemma tri_aux (j : ℕ) : j * (j - 1) / 2 * 2 = j * (j - 1) ∧
    j * (j + 1) / 2 = j * (j - 1) / 2 + j := by
  have h1 : 2 ∣ j * (j - 1) := (Nat.even_mul_pred_self j).two_dvd
  have h2 : j * (j + 1) = j * (j - 1) + 2 * j := by
    rcases j with _ | j
    · simp
    · simp only [Nat.add_sub_cancel]
      ring
  constructor
  · exact Nat.div_mul_cancel h1
  · omega

/-- Indicator that `k` is a sum of `j` consecutive positive integers. -/
def cc (k j : ℕ) : ℕ :=
  if 1 ≤ j ∧ j * (j + 1) / 2 ≤ k ∧ j ∣ k - j * (j - 1) / 2 then 1 else 0

lemma cc_le (k j : ℕ) : cc k j ≤ 1 := by
  unfold cc
  split_ifs <;> omega

lemma stair_eq (k j m : ℕ) (hj : 1 ≤ j) (hm : j * (j - 1) / 2 = m) :
    dyckStaircase k j = if k < m + j then 0 else (k - m) / j := by
  obtain ⟨_, h2⟩ := tri_aux j
  have hj0 : j ≠ 0 := by omega
  unfold dyckStaircase
  rw [hm] at h2
  rw [h2, hm]
  simp [hj0]

lemma delta_eq (k j : ℕ) (hk : 1 ≤ k) : dyckDelta k j = (cc k j : ℤ) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [dyckDelta, dyckStaircase, cc]
  · obtain ⟨h1, h2⟩ := tri_aux j
    generalize hm : j * (j - 1) / 2 = m at h1 h2
    have hs := stair_eq k j m hj hm
    have hs' := stair_eq (k - 1) j m hj hm
    unfold dyckDelta
    rw [hs, hs']
    unfold cc
    rw [h2, hm]
    by_cases hc : k < m + j
    · have hc' : k - 1 < m + j := by omega
      have hn : ¬ (1 ≤ j ∧ m + j ≤ k ∧ j ∣ k - m) := by
        rintro ⟨_, h, _⟩
        omega
      rw [if_pos hc, if_pos hc', if_neg hn]
      simp
    · by_cases hc2 : k = m + j
      · have hc' : k - 1 < m + j := by omega
        have hd : (1 ≤ j ∧ m + j ≤ k ∧ j ∣ k - m) := by
          refine ⟨hj, by omega, ?_⟩
          have : k - m = j := by omega
          rw [this]
        have hq : (k - m) / j = 1 := by
          have : k - m = j := by omega
          rw [this]
          exact Nat.div_self hj
        rw [if_neg hc, if_pos hc', if_pos hd, hq]
        simp
      · have hc' : ¬ k - 1 < m + j := by omega
        obtain ⟨n, hn⟩ : ∃ n, k - m = n + 1 := ⟨k - m - 1, by omega⟩
        have hn' : k - 1 - m = n := by omega
        rw [if_neg hc, if_neg hc', hn', hn, Nat.succ_div]
        by_cases hdv : j ∣ n + 1
        · have hd : (1 ≤ j ∧ m + j ≤ k ∧ j ∣ n + 1) := ⟨hj, by omega, hdv⟩
          rw [if_pos hd, if_pos hdv]
          push_cast
          ring
        · have hd : ¬ (1 ≤ j ∧ m + j ≤ k ∧ j ∣ n + 1) := by
            rintro ⟨_, _, h⟩
            exact hdv h
          rw [if_neg hd, if_neg hdv]
          push_cast
          ring

lemma w_zero (k : ℕ) : srsWidth k 0 = 0 := by simp [srsWidth]

lemma w_succ (k j : ℕ) :
    srsWidth k (j + 1) = srsWidth k j + (-1) ^ j * dyckDelta k (j + 1) := by
  unfold srsWidth
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp

lemma le_rowLen (k j : ℕ) : j ≤ rowLen k ↔ j * (j + 1) / 2 ≤ k := by
  unfold rowLen
  have hs : 1 ≤ Nat.sqrt (8 * k + 1) := Nat.le_sqrt.mpr (by omega)
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have e : j * 2 ≤ Nat.sqrt (8 * k + 1) - 1 ↔ 2 * j + 1 ≤ Nat.sqrt (8 * k + 1) := by omega
  rw [e, Nat.le_sqrt]
  have h2 : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd
  have h3 : (2 * j + 1) * (2 * j + 1) = 4 * (j * (j + 1)) + 1 := by ring
  rw [h3]
  omega

lemma runs_card (w : ℕ → ℤ) (R h : ℕ) :
    ((Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter fun p : ℕ × ℕ =>
      p.1 ≤ p.2 ∧ (∀ j ∈ Finset.Icc p.1 p.2, (h : ℤ) ≤ w j) ∧
      (p.1 = 1 ∨ w (p.1 - 1) < (h : ℤ)) ∧ (p.2 = R ∨ w (p.2 + 1) < (h : ℤ))).card =
    ((Finset.Icc 1 R).filter fun j => (h : ℤ) ≤ w j ∧ (j = 1 ∨ w (j - 1) < (h : ℤ))).card := by
  classical
  rw [← Finset.card_image_of_injOn (f := Prod.fst)]
  · congr 1
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨⟨h1, h2⟩, h3, h4⟩, hab, hall, hl, hr⟩, rfl⟩
      refine ⟨⟨h1, by simpa using hab.trans h4⟩, ?_, hl⟩
      exact hall a (by simp [hab])
    · rintro ⟨⟨h1, h2⟩, hj, hl⟩
      let P : ℕ → Prop := fun r => j ≤ r ∧ ∀ i ∈ Finset.Icc j r, (h : ℤ) ≤ w i
      have hPj : P j := ⟨le_refl j, fun i hi => by
        have : i = j := by simp at hi; omega
        subst this; exact hj⟩
      have hspec : P (Nat.findGreatest P R) := Nat.findGreatest_spec (P := P) h2 hPj
      have hle : Nat.findGreatest P R ≤ R := Nat.findGreatest_le R
      have hs1 := hspec.1
      refine ⟨(j, Nat.findGreatest P R), ⟨⟨⟨h1, h2⟩, ⟨by omega, hle⟩⟩, hspec.1, fun i hi => hspec.2 i (Finset.mem_Icc.mpr hi), hl, ?_⟩, rfl⟩
      by_cases hr : Nat.findGreatest P R = R
      · exact Or.inl hr
      · right
        have hnp : ¬ P (Nat.findGreatest P R + 1) :=
          Nat.findGreatest_is_greatest (P := P) (n := R) (k := Nat.findGreatest P R + 1) (by omega) (by omega)
        by_contra hcon
        push Not at hcon
        apply hnp
        refine ⟨by omega, fun i hi => ?_⟩
        simp only [Finset.mem_Icc] at hi
        by_cases hi' : i ≤ Nat.findGreatest P R
        · exact hspec.2 i (by simp; omega)
        · have : i = Nat.findGreatest P R + 1 := by omega
          subst this
          exact hcon
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hp hq
    obtain ⟨⟨⟨p1, p2⟩, p3, p4⟩, hab, hall, hl, hr⟩ := hp
    obtain ⟨⟨⟨q1, q2⟩, q3, q4⟩, hab', hall', hl', hr'⟩ := hq
    have hpq' : p.1 = q.1 := hpq
    have key : ∀ x y : ℕ × ℕ, x.1 = y.1 → x.1 ≤ x.2 → y.2 ≤ R →
        (∀ j, y.1 ≤ j ∧ j ≤ y.2 → (h : ℤ) ≤ w j) → (x.2 = R ∨ w (x.2 + 1) < (h : ℤ)) →
        y.2 ≤ x.2 := by
      intro x y hxy hx hy hall hr
      by_contra hlt
      push Not at hlt
      rcases hr with hr | hr
      · omega
      · have := hall (x.2 + 1) (by omega)
        omega
    have e1 := key p q hpq' hab q4 hall' hr
    have e2 := key q p hpq'.symm hab' p4 hall hr'
    exact Prod.ext hpq' (le_antisymm e2 e1)

lemma cc_eq_one_iff (k j : ℕ) (hj : 1 ≤ j) :
    cc k j = 1 ↔ ∃ a, 1 ≤ a ∧ 2 * k = j * (2 * a + j - 1) := by
  obtain ⟨h1, h2⟩ := tri_aux j
  generalize hm : j * (j - 1) / 2 = m at h1 h2
  unfold cc
  rw [h2, hm]
  have e : ∀ a : ℕ, 2 * a + j - 1 = 2 * a + (j - 1) := fun a => by omega
  constructor
  · intro h
    have hC : 1 ≤ j ∧ m + j ≤ k ∧ j ∣ k - m := by
      by_contra hc
      rw [if_neg hc] at h
      omega
    obtain ⟨_, h3, c, hc⟩ := hC
    refine ⟨c, ?_, ?_⟩
    · by_contra hc0
      have : c = 0 := by omega
      subst this
      omega
    · rw [e, Nat.mul_add, ← h1]
      have hk' : k = m + j * c := by omega
      rw [hk']
      ring
  · rintro ⟨a, ha, hk⟩
    rw [e, Nat.mul_add, ← h1] at hk
    have hja : j * (2 * a) = 2 * (j * a) := by ring
    have hk' : k = j * a + m := by omega
    have hle : j ≤ j * a := Nat.le_mul_of_pos_right j ha
    have hC : 1 ≤ j ∧ m + j ≤ k ∧ j ∣ k - m :=
      ⟨hj, by omega, ⟨a, by omega⟩⟩
    rw [if_pos hC]

lemma two_pow_mul_odd_inj (s s' M M' : ℕ) (hM : Odd M) (hM' : Odd M')
    (h : 2 ^ s * M = 2 ^ s' * M') : s = s' := by
  wlog hle : s ≤ s' generalizing s s' M M'
  · exact (this s' s M' M hM' hM h.symm (by omega)).symm
  by_contra hne
  have hlt : s < s' := lt_of_le_of_ne hle hne
  obtain ⟨d, rfl⟩ : ∃ d, s' = s + d + 1 := ⟨s' - s - 1, by omega⟩
  have h2 : 2 ^ s * M = 2 ^ s * (2 * (2 ^ d * M')) := by
    rw [h]
    ring
  have h3 : M = 2 * (2 ^ d * M') := Nat.eq_of_mul_eq_mul_left (by positivity) h2
  obtain ⟨m, hm⟩ := hM
  omega

lemma even_data (k i : ℕ) (hi1 : 1 ≤ i) (hev : Even i) (hc : cc k i = 1) :
    ∃ s0 t M, t = i / 2 ^ (i.factorization 2) ∧ 2 ^ (s0 + 1) * t = i ∧
      Odd t ∧ Odd M ∧ i + 1 ≤ M ∧ 2 * k = i * M := by
  obtain ⟨a, ha, hk⟩ := (cc_eq_one_iff k i hi1).mp hc
  have hdec := Nat.ordProj_mul_ordCompl_eq_self i 2
  have hodd : Odd (i / 2 ^ (i.factorization 2)) :=
    Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (by omega))
  obtain ⟨s0, hs0⟩ : ∃ s0, i.factorization 2 = s0 + 1 := by
    rcases h : i.factorization 2 with _ | s0
    · exfalso
      rw [h] at hodd
      simp only [pow_zero, Nat.div_one] at hodd
      exact (Nat.not_even_iff_odd.mpr hodd) hev
    · exact ⟨s0, rfl⟩
  obtain ⟨r, hr⟩ := hev
  refine ⟨s0, i / 2 ^ (i.factorization 2), 2 * a + i - 1, rfl, ?_, hodd,
    ⟨a + r - 1, by omega⟩, by omega, hk⟩
  rw [← hs0]
  exact hdec

lemma even_le_odd (k J : ℕ) :
    ((Finset.Icc 1 J).filter (fun i => Even i ∧ cc k i = 1)).card ≤
    ((Finset.Icc 1 J).filter (fun i => Odd i ∧ cc k i = 1)).card := by
  apply Finset.card_le_card_of_injOn (fun i => i / 2 ^ (i.factorization 2))
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hi ⊢
    obtain ⟨⟨hi1, hiJ⟩, hev, hc⟩ := hi
    obtain ⟨s0, t, M, ht, hdec, hodd, hMo, hM1, hk⟩ := even_data k i hi1 hev hc
    rw [← ht]
    obtain ⟨r, hr⟩ := hodd
    have hu : 1 ≤ 2 ^ s0 := Nat.one_le_two_pow
    have hti : t ≤ i := by
      rw [← hdec]
      exact Nat.le_mul_of_pos_left t (by positivity)
    have hti1 : 1 ≤ t := by omega
    have hc' : cc k t = 1 := by
      rw [cc_eq_one_iff k t hti1]
      have hum : M ≤ 2 ^ s0 * M := Nat.le_mul_of_pos_left M hu
      obtain ⟨a', ha'⟩ : ∃ a', 2 ^ s0 * M = r + a' := Nat.exists_eq_add_of_le (by omega)
      refine ⟨a', by omega, ?_⟩
      have e1 : 2 * a' + t - 1 = 2 * (2 ^ s0 * M) := by omega
      rw [e1, hk, ← hdec]
      ring
    exact ⟨⟨hti1, by omega⟩, ⟨r, hr⟩, hc'⟩
  · intro i hi i' hi' hii
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hi hi'
    obtain ⟨⟨hi1, hiJ⟩, hev, hc⟩ := hi
    obtain ⟨⟨hi1', hiJ'⟩, hev', hc'⟩ := hi'
    obtain ⟨s0, t, M, ht, hdec, hodd, hMo, hM1, hk⟩ := even_data k i hi1 hev hc
    obtain ⟨s0', t', M', ht', hdec', hodd', hMo', hM1', hk'⟩ := even_data k i' hi1' hev' hc'
    have htt : t = t' := by
      rw [ht, ht']
      exact hii
    subst htt
    have htpos : 0 < t := hodd.pos
    have e : 2 ^ (s0 + 1) * M = 2 ^ (s0' + 1) * M' := by
      have h1 : t * (2 ^ (s0 + 1) * M) = t * (2 ^ (s0' + 1) * M') := by
        calc t * (2 ^ (s0 + 1) * M) = (2 ^ (s0 + 1) * t) * M := by ring
          _ = i * M := by rw [hdec]
          _ = 2 * k := hk.symm
          _ = i' * M' := hk'
          _ = (2 ^ (s0' + 1) * t) * M' := by rw [hdec']
          _ = t * (2 ^ (s0' + 1) * M') := by ring
      exact Nat.eq_of_mul_eq_mul_left htpos h1
    have := two_pow_mul_odd_inj _ _ _ _ hMo hMo' e
    rw [← hdec, ← hdec', this]

lemma sum_cc_eq (k J : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ i ∈ Finset.Icc 1 J, if P i then cc k i else 0) =
      ((Finset.Icc 1 J).filter (fun i => P i ∧ cc k i = 1)).card := by
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  have := cc_le k i
  by_cases hp : P i
  · rcases (by omega : cc k i = 0 ∨ cc k i = 1) with h | h <;> simp [hp, h]
  · simp [hp]

lemma w_eq (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    srsWidth k j = ((∑ i ∈ Finset.Icc 1 j, if Odd i then cc k i else 0 : ℕ) : ℤ) -
      ((∑ i ∈ Finset.Icc 1 j, if Even i then cc k i else 0 : ℕ) : ℤ) := by
  induction j with
  | zero => simp [w_zero]
  | succ j ih =>
    rw [w_succ, ih, delta_eq k (j + 1) hk, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega)]
    rcases Nat.even_or_odd j with hj | hj
    · have h1 : Odd (j + 1) := hj.add_one
      have h2 : ¬ Even (j + 1) := Nat.not_even_iff_odd.mpr h1
      rw [hj.neg_one_pow, if_pos h1, if_neg h2]
      push_cast
      ring
    · have h1 : Even (j + 1) := hj.add_one
      have h2 : ¬ Odd (j + 1) := Nat.not_odd_iff_even.mpr h1
      rw [hj.neg_one_pow, if_neg h2, if_pos h1]
      push_cast
      ring

lemma w_nonneg (k : ℕ) (hk : 1 ≤ k) (j : ℕ) : 0 ≤ srsWidth k j := by
  rw [w_eq k hk j, sum_cc_eq k j (fun i => Odd i), sum_cc_eq k j (fun i => Even i)]
  have := even_le_odd k j
  omega

lemma inner_count (k : ℕ) (hk : 1 ≤ k) (M j : ℕ) (hj1 : 1 ≤ j)
    (hM : (srsWidth k j).toNat ≤ M) :
    ((Finset.Icc 1 M).filter (fun h : ℕ =>
      (h : ℤ) ≤ srsWidth k j ∧ (j = 1 ∨ srsWidth k (j - 1) < (h : ℤ)))).card =
      if Odd j then cc k j else 0 := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hstep := w_succ k j'
  rw [delta_eq k (j' + 1) hk] at hstep
  have hnn := w_nonneg k hk j'
  have hc := cc_le k (j' + 1)
  have hz : j' = 0 → srsWidth k j' = 0 := by
    rintro rfl
    exact w_zero k
  simp only [Nat.add_sub_cancel]
  rcases Nat.even_or_odd j' with hj | hj
  · have h1 : Odd (j' + 1) := hj.add_one
    rw [if_pos h1]
    rw [hj.neg_one_pow] at hstep
    rcases (by omega : cc k (j' + 1) = 0 ∨ cc k (j' + 1) = 1) with h0 | h0
    · rw [h0]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro h hh
      simp only [Finset.mem_Icc] at hh
      rw [h0] at hstep
      push Not
      intro hle
      constructor
      · intro heq
        have : j' = 0 := by omega
        have := hz this
        omega
      · omega
    · rw [h0]
      rw [h0] at hstep
      rw [Finset.card_eq_one]
      refine ⟨(srsWidth k j').toNat + 1, ?_⟩
      ext h
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      rw [hstep] at hM ⊢
      constructor
      · rintro ⟨⟨h1', h2'⟩, h3', h4'⟩
        have : srsWidth k j' < (h : ℤ) := by
          rcases h4' with h4' | h4'
          · have : j' = 0 := by omega
            have := hz this
            omega
          · exact h4'
        omega
      · intro hh
        subst hh
        refine ⟨⟨by omega, by omega⟩, by omega, Or.inr (by omega)⟩
  · have h1 : ¬ Odd (j' + 1) := Nat.not_odd_iff_even.mpr hj.add_one
    rw [if_neg h1]
    rw [hj.neg_one_pow] at hstep
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h hh
    simp only [Finset.mem_Icc] at hh
    push Not
    intro hle
    constructor
    · intro heq
      have : j' = 0 := by omega
      subst this
      exact absurd hj (by decide)
    · omega

lemma octant_eq (k : ℕ) (hk : 1 ≤ k) :
    octantSubparts k = ∑ j ∈ Finset.Icc 1 (rowLen k), if Odd j then cc k j else 0 := by
  unfold octantSubparts
  have h1 : ∀ h ∈ Finset.Icc 1 (maxWidth k), layerSubparts k h =
      ((Finset.Icc 1 (rowLen k)).filter fun j =>
        (h : ℤ) ≤ srsWidth k j ∧ (j = 1 ∨ srsWidth k (j - 1) < (h : ℤ))).card := by
    intro h _
    exact runs_card (srsWidth k) (rowLen k) h
  rw [Finset.sum_congr rfl h1]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_Icc.mp hj
  have hM : (srsWidth k j).toNat ≤ maxWidth k :=
    Finset.le_sup (f := fun j => (srsWidth k j).toNat) hj
  rw [← Finset.card_filter]
  exact inner_count k hk (maxWidth k) j hj'.1 hM

lemma odd_count (k : ℕ) :
    oddConsecPartitions k = ∑ j ∈ Finset.Icc 1 (rowLen k), if Odd j then cc k j else 0 := by
  rw [sum_cc_eq k (rowLen k) (fun j => Odd j)]
  unfold oddConsecPartitions
  apply Finset.card_bij (fun p _ => p.2)
  · rintro ⟨a, L⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨ha1, ha2⟩, hL1, hL2⟩, hodd, hsum⟩ := hp
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_range_id,
      smul_eq_mul] at hsum
    obtain ⟨h1, h2⟩ := tri_aux L
    have hle : L ≤ L * a := Nat.le_mul_of_pos_right L ha1
    refine ⟨⟨hL1, ?_⟩, hodd, ?_⟩
    · rw [le_rowLen]
      omega
    · unfold cc
      rw [if_pos]
      refine ⟨hL1, by omega, ⟨a, by omega⟩⟩
  · rintro ⟨a, L⟩ hp ⟨b, L'⟩ hq hpq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hq
    simp only at hpq
    subst hpq
    obtain ⟨⟨⟨ha1, ha2⟩, hL1, hL2⟩, hodd, hsum⟩ := hp
    obtain ⟨⟨⟨hb1, hb2⟩, _, _⟩, _, hsum'⟩ := hq
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_range_id,
      smul_eq_mul] at hsum hsum'
    have : L * a = L * b := by omega
    have := Nat.eq_of_mul_eq_mul_left (by omega) this
    rw [this]
  · intro L hL
    simp only [Finset.mem_filter, Finset.mem_Icc] at hL
    obtain ⟨⟨hL1, hL2⟩, hodd, hcL⟩ := hL
    obtain ⟨h1, h2⟩ := tri_aux L
    have hLR := (le_rowLen k L).mp hL2
    unfold cc at hcL
    have hC : 1 ≤ L ∧ L * (L + 1) / 2 ≤ k ∧ L ∣ k - L * (L - 1) / 2 := by
      by_contra hc
      rw [if_neg hc] at hcL
      omega
    obtain ⟨_, _, c, hc⟩ := hC
    have hc1 : 1 ≤ c := by
      by_contra hc0
      have : c = 0 := by omega
      subst this
      omega
    have hle : L ≤ L * c := Nat.le_mul_of_pos_right L hc1
    have hle2 : c ≤ L * c := Nat.le_mul_of_pos_left c hL1
    refine ⟨(c, L), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨hc1, by omega⟩, hL1, by omega⟩, hodd, ?_⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_range_id,
      smul_eq_mul]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a285901.main := by
  intro n hn
  unfold a285901
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 := (Finset.mem_Icc.mp hk).1
  rw [octant_eq k hk1, odd_count k]
