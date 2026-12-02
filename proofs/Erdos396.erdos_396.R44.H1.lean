import OMAReductions.R_Erdos396_erdos_396_R44

theorem OMA.aux_sum_val_factorial (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m)]
    ring

theorem OMA.aux_val_eq (p E a b : ℕ) [hp : Fact p.Prime] (hd : p ^ E ∣ a + b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hbE : ¬ p ^ E ∣ b) : padicValNat p a = padicValNat p b := by
  have hiff : ∀ j, j ≤ E → (p ^ j ∣ a ↔ p ^ j ∣ b) := by
    intro j hj
    have hj' : p ^ j ∣ a + b := (pow_dvd_pow p hj).trans hd
    exact ⟨fun h => (Nat.dvd_add_right h).mp hj', fun h => (Nat.dvd_add_left h).mp hj'⟩
  have hb1 : padicValNat p b < E := by
    by_contra hcon
    exact hbE ((pow_dvd_pow p (not_lt.mp hcon)).trans pow_padicValNat_dvd)
  have hb2 : padicValNat p a < E := by
    by_contra hcon
    exact hbE ((hiff _ le_rfl).mp ((pow_dvd_pow p (not_lt.mp hcon)).trans pow_padicValNat_dvd))
  apply le_antisymm
  · exact (padicValNat_dvd_iff_le hb).mp ((hiff _ hb2.le).mp pow_padicValNat_dvd)
  · exact (padicValNat_dvd_iff_le ha).mp ((hiff _ hb1.le).mpr pow_padicValNat_dvd)

theorem OMA.aux_val_desc (p k n : ℕ) [hp : Fact p.Prime] (hkn : k < n) :
    padicValNat p (n.descFactorial (k + 1)) = ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) := by
  have h : (n.descFactorial (k + 1)).factorization p =
      ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by
      have := Finset.mem_range.mp hi; omega), Finsupp.finsetSum_apply]
  simpa only [Nat.factorization_def _ hp.out] using h

theorem OMA.aux_desc_zero_tail (p k n v : ℕ) [hp : Fact p.Prime] (hkn : k < n) (hv : p ^ v ∣ n)
    (hk : k < p ^ v) :
    padicValNat p (n.descFactorial (k + 1)) = padicValNat p n + padicValNat p k.factorial := by
  rw [OMA.aux_val_desc p k n hkn, Finset.sum_range_succ', Nat.sub_zero, ← OMA.aux_sum_val_factorial, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  refine OMA.aux_val_eq p v _ _ ?_ (by omega) (by omega) ?_
  · have e : n - (i + 1) + (i + 1) = n := by omega
    rw [e]; exact hv
  · intro h
    have := Nat.le_of_dvd (by omega) h
    omega

theorem OMA.aux_cb_shift (p n v : ℕ) [hp : Fact p.Prime] (hn : 0 < n) (hv : p ^ v ∣ n) :
    padicValNat p n.centralBinom = padicValNat p (n / p ^ v).centralBinom := by
  have hpv : 0 < p ^ v := pow_pos hp.out.pos v
  obtain ⟨m, hm⟩ := hv
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm; omega
    · exact h
  have hdiv : n / p ^ v = m := by rw [hm]; exact Nat.mul_div_cancel_left m hpv
  rw [hdiv]
  have hmn : m ≤ n := by rw [hm]; exact Nat.le_mul_of_pos_left m hpv
  have hlog : Nat.log p (2 * m) < Nat.log p (2 * n) + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  have hlog2 : Nat.log p (2 * n) < Nat.log p (2 * n) + 1 + v := by omega
  have e1 : 2 * n - n = n := by omega
  have e2 : 2 * m - m = m := by omega
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : n ≤ 2 * n) hlog2,
    padicValNat_choose (by omega : m ≤ 2 * m) hlog, e1, e2]
  have key : ∀ j, (p ^ (j + v) ≤ n % p ^ (j + v) + n % p ^ (j + v)) ↔
      (p ^ j ≤ m % p ^ j + m % p ^ j) := by
    intro j
    have e : n % p ^ (j + v) = m % p ^ j * p ^ v := by
      rw [hm, pow_add, mul_comm (p ^ v) m, Nat.mul_mod_mul_right]
    rw [e, pow_add, ← add_mul]
    exact Nat.mul_le_mul_right_iff hpv
  have small : ∀ i, i ≤ v → n % p ^ i = 0 := by
    intro i hi
    apply Nat.mod_eq_zero_of_dvd
    rw [hm]
    exact Dvd.dvd.mul_right (pow_dvd_pow p hi) m
  symm
  apply Finset.card_nbij' (fun j => j + v) (fun i => i - v)
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hj
    dsimp only
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, (key j).mpr hj.2⟩
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hi
    dsimp only
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    have hiv : v < i := by
      by_contra hcon
      have h0 := small i (by omega)
      have hpi : 0 < p ^ i := pow_pos hp.out.pos i
      have := hi.2
      rw [h0] at this
      omega
    have e : i - v + v = i := by omega
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have := hi.2
    rw [← e] at this
    exact (key (i - v)).mp this
  · intro j _
    show j + v - v = j
    omega
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hi
    have hiv : v < i := by
      by_contra hcon
      have h0 := small i (by omega)
      have hpi : 0 < p ^ i := pow_pos hp.out.pos i
      have := hi.2
      rw [h0] at this
      omega
    show i - v + v = i
    omega

theorem OMA.aux_main : (∀ p k n : ℕ, p.Prime → k < n →
    (n.centralBinom).factorization p =
      ((n / p ^ n.factorization p).centralBinom).factorization p ∧
    (k < p ^ n.factorization p →
      (n.descFactorial (k + 1)).factorization p =
        n.factorization p + (k.factorial).factorization p)) ∧
  (∀ k n : ℕ, k < n →
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      (∀ p : ℕ, p.Prime → k < p ^ n.factorization p →
        p ^ (2 * n.factorization p + (k.factorial).factorization p) ≤ 2 * n) ∧
      n.descFactorial (k + 1) ∣ n.centralBinom)) := by
  have partA : ∀ p k n : ℕ, p.Prime → k < n →
      (n.centralBinom).factorization p =
        ((n / p ^ n.factorization p).centralBinom).factorization p ∧
      (k < p ^ n.factorization p →
        (n.descFactorial (k + 1)).factorization p =
          n.factorization p + (k.factorial).factorization p) := by
    intro p k n hp hkn
    have : Fact p.Prime := ⟨hp⟩
    have hv : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    constructor
    · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      exact OMA.aux_cb_shift p n _ (by omega) hv
    · intro hk
      have := OMA.aux_desc_zero_tail p k n _ hkn hv hk
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      exact this
  refine ⟨partA, ?_⟩
  intro k n hkn
  refine ⟨fun hdvd => ⟨?_, hdvd⟩, fun h => h.2⟩
  intro p hp hk
  obtain ⟨hA1, hA2⟩ := partA p k n hp hkn
  have hA2' := hA2 hk
  have hd0 : n.descFactorial (k + 1) ≠ 0 := by
    have := Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega : ¬ n < k + 1)
    exact this
  have hle : (n.descFactorial (k + 1)).factorization p ≤ n.centralBinom.factorization p :=
    (Nat.factorization_le_iff_dvd hd0 (Nat.centralBinom_ne_zero n)).mpr hdvd p
  have hv : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hpv : 0 < p ^ n.factorization p := pow_pos hp.pos _
  have hmpos : 0 < n / p ^ n.factorization p :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hv) hpv
  have hchoose : p ^ ((n / p ^ n.factorization p).centralBinom).factorization p ≤
      2 * (n / p ^ n.factorization p) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.pow_factorization_choose_le (by omega)
  have h1 : p ^ (n.factorization p + (k.factorial).factorization p) ≤
      2 * (n / p ^ n.factorization p) := by
    refine le_trans (Nat.pow_le_pow_right hp.pos ?_) hchoose
    omega
  have e : p ^ n.factorization p * (n / p ^ n.factorization p) = n := Nat.mul_div_cancel' hv
  calc p ^ (2 * n.factorization p + (k.factorial).factorization p)
      = p ^ n.factorization p * p ^ (n.factorization p + (k.factorial).factorization p) := by
        rw [← pow_add]; congr 1; omega
    _ ≤ p ^ n.factorization p * (2 * (n / p ^ n.factorization p)) := Nat.mul_le_mul_left _ h1
    _ = 2 * (p ^ n.factorization p * (n / p ^ n.factorization p)) := by ring
    _ = 2 * n := by rw [e]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R44.H1 := OMA.aux_main
