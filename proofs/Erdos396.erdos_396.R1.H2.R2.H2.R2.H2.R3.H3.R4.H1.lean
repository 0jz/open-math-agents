import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R4

theorem OMA.aux_sum_val_factorial (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m)]
    ring

theorem OMA.aux_sum_shift (p k n E : ℕ) [hp : Fact p.Prime] (hkn : k < n) (hd : p ^ E ∣ n + 1)
    (hE : padicValNat p (k + 1).factorial < E) :
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = padicValNat p (k + 1).factorial := by
  rw [← OMA.aux_sum_val_factorial]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < k + 1 := Finset.mem_range.mp hi
  have hne : n - i ≠ 0 := by omega
  have hsum : n - i + (i + 1) = n + 1 := by omega
  have hiff : ∀ j, j ≤ E → (p ^ j ∣ n - i ↔ p ^ j ∣ i + 1) := by
    intro j hj
    have hj' : p ^ j ∣ n - i + (i + 1) := by
      rw [hsum]; exact (pow_dvd_pow p hj).trans hd
    exact ⟨fun h => (Nat.dvd_add_right h).mp hj', fun h => (Nat.dvd_add_left h).mp hj'⟩
  have hb1 : padicValNat p (i + 1) < E := by
    have h1 : i + 1 ∣ (k + 1).factorial := Nat.dvd_factorial (by omega) (by omega)
    have h2 : p ^ padicValNat p (i + 1) ∣ (k + 1).factorial := pow_padicValNat_dvd.trans h1
    have := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp h2
    omega
  have hb2 : padicValNat p (n - i) < E := by
    by_contra hcon
    have h1 : p ^ E ∣ n - i := (pow_dvd_pow p (not_lt.mp hcon)).trans pow_padicValNat_dvd
    have h2 : p ^ E ∣ i + 1 := (hiff _ le_rfl).mp h1
    have := (padicValNat_dvd_iff_le (by omega : i + 1 ≠ 0)).mp h2
    omega
  apply le_antisymm
  · exact (padicValNat_dvd_iff_le (by omega)).mp ((hiff _ hb2.le).mp pow_padicValNat_dvd)
  · exact (padicValNat_dvd_iff_le hne).mp ((hiff _ hb1.le).mpr pow_padicValNat_dvd)

theorem OMA.aux_val_desc (p k n : ℕ) [hp : Fact p.Prime] (hkn : k < n) :
    padicValNat p (n.descFactorial (k + 1)) = ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) := by
  have h : (n.descFactorial (k + 1)).factorization p =
      ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by
      have := Finset.mem_range.mp hi; omega), Finsupp.finsetSum_apply]
  simpa only [Nat.factorization_def _ hp.out] using h

theorem OMA.aux_main : ∀ k n : ℕ, k + 1 ≤ n → (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 →
    ∃ L : ℕ → ℕ, ∀ p : ℕ, p.Prime → p ≤ k + 1 →
      p ^ L p ∣ n + 1 ∧
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤ L p := by
  intro k n hkn hd
  refine ⟨fun p => padicValNat p (n + 1), ?_⟩
  intro p hp hpk
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨pow_padicValNat_dvd, ?_⟩
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  have hv1 : 1 ≤ padicValNat p (k + 1).factorial :=
    one_le_padicValNat_of_dvd (Nat.factorial_ne_zero _) ((Nat.Prime.dvd_factorial hp).mpr hpk)
  have h2 : p ^ (2 * padicValNat p (k + 1).factorial) ∣ n + 1 := by
    rw [mul_comm, pow_mul]
    exact (pow_dvd_pow_of_dvd pow_padicValNat_dvd 2).trans hd
  have hv2 := (padicValNat_dvd_iff_le (by omega : n + 1 ≠ 0)).mp h2
  have hs := OMA.aux_sum_shift p k n (padicValNat p (n + 1)) (by omega) pow_padicValNat_dvd (by omega)
  have hdesc := OMA.aux_val_desc p k n (by omega)
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.choose_pos hkn).ne'] at hdesc
  show _ ≤ padicValNat p (n + 1)
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R4.H1 := OMA.aux_main
