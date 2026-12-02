import OMAReductions.R_Erdos396_erdos_396_R39

theorem OMA.aux_smooth_fac (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (e : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ P, p ^ e p).factorization q = if q ∈ P then e q else 0 := by
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hP p hp).ne_zero),
    Finsupp.finsetSum_apply]
  have h : ∀ p ∈ P, (p ^ e p).factorization q = if p = q then e p else 0 := by
    intro p hp
    rw [Nat.factorization_pow, (hP p hp).factorization]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq]
  rw [Finset.sum_congr rfl h]
  by_cases hq : q ∈ P
  · rw [if_pos hq, Finset.sum_eq_single_of_mem q hq (fun b _ hb => if_neg hb), if_pos rfl]
  · rw [if_neg hq]
    apply Finset.sum_eq_zero
    intro p hp
    rw [if_neg (fun (hpq : p = q) => hq (hpq ▸ hp))]

theorem OMA.aux_smooth_ne (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (e : ℕ → ℕ) :
    (∏ p ∈ P, p ^ e p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (hP p hp).ne_zero)

theorem OMA.aux_smooth_dvd (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m : ℕ) (hm : m ≠ 0) :
    (∏ p ∈ P, p ^ m.factorization p) ∣ m := by
  rw [← Nat.factorization_prime_le_iff_dvd (OMA.aux_smooth_ne P hP _) hm]
  intro q _
  rw [OMA.aux_smooth_fac P hP]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem OMA.aux_rough (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m : ℕ) (hm : m ≠ 0) (q : ℕ)
    (hq : q.Prime) (hqP : q ∈ P) : ¬ q ∣ m / (∏ p ∈ P, p ^ m.factorization p) := by
  intro hd
  have hS := OMA.aux_smooth_dvd P hP m hm
  have hpos : 0 < m / (∏ p ∈ P, p ^ m.factorization p) :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hS) (Nat.pos_of_ne_zero (OMA.aux_smooth_ne P hP _))
  have h1 := Nat.Prime.factorization_pos_of_dvd hq hpos.ne' hd
  rw [Nat.factorization_div hS, Finsupp.tsub_apply, OMA.aux_smooth_fac P hP, if_pos hqP] at h1
  omega

theorem OMA.aux_smooth_prime_mem (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (e : ℕ → ℕ) (q : ℕ)
    (hq : q.Prime) (hd : q ∣ ∏ p ∈ P, p ^ e p) : q ∈ P := by
  have h1 := Nat.Prime.factorization_pos_of_dvd hq (OMA.aux_smooth_ne P hP e) hd
  rw [OMA.aux_smooth_fac P hP] at h1
  by_contra h
  rw [if_neg h] at h1
  omega

theorem OMA.aux_prod_dvd_cop (s : Finset ℕ) (f : ℕ → ℕ) (a : ℕ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j)) (hd : ∀ i ∈ s, f i ∣ a) :
    (∏ i ∈ s, f i) ∣ a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · rw [Nat.coprime_prod_right_iff]
      intro j hj
      exact hc x (Finset.mem_insert_self x s) j (Finset.mem_insert_of_mem hj)
        (fun h => hx (h ▸ hj))
    · exact hd x (Finset.mem_insert_self x s)
    · exact ih (fun i hi j hj hij => hc i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij) (fun i hi => hd i (Finset.mem_insert_of_mem hi))

theorem OMA.aux_main : ∀ k n : ℕ, k < n →
    let P_le := (Finset.range (k + 1)).filter Nat.Prime
    (∀ i ∈ Finset.range (k + 1),
      (∏ p ∈ P_le, p ^ (n - i).factorization p) ∣ (n - i) ∧
      ∀ q : ℕ, q.Prime → q ≤ k →
        ¬ q ∣ (n - i) / (∏ p ∈ P_le, p ^ (n - i).factorization p)) ∧
    (∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1), i ≠ j →
      Nat.Coprime
        ((n - i) / (∏ p ∈ P_le, p ^ (n - i).factorization p))
        ((n - j) / (∏ p ∈ P_le, p ^ (n - j).factorization p))) ∧
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ((∏ i ∈ Finset.range (k + 1), ∏ p ∈ P_le, p ^ (n - i).factorization p) ∣ n.centralBinom ∧
        ∀ i ∈ Finset.range (k + 1),
          ((n - i) / (∏ p ∈ P_le, p ^ (n - i).factorization p)) ∣ n.centralBinom)) := by
  intro k n hkn P
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hmem : ∀ q : ℕ, q.Prime → q ≤ k → q ∈ P := fun q hq hqk =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
  have hPle : ∀ q ∈ P, q ≤ k := fun q hq => by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
    omega
  have hne : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := fun i hi => by
    have := Finset.mem_range.mp hi
    omega
  have hSd : ∀ i ∈ Finset.range (k + 1), (∏ p ∈ P, p ^ (n - i).factorization p) ∣ (n - i) :=
    fun i hi => OMA.aux_smooth_dvd P hP _ (hne i hi)
  have hcd : ∀ i ∈ Finset.range (k + 1),
      (n - i) / (∏ p ∈ P, p ^ (n - i).factorization p) ∣ n - i :=
    fun i hi => Nat.div_dvd_of_dvd (hSd i hi)
  have hrough : ∀ i ∈ Finset.range (k + 1), ∀ q : ℕ, q.Prime → q ≤ k →
      ¬ q ∣ (n - i) / (∏ p ∈ P, p ^ (n - i).factorization p) :=
    fun i hi q hq hqk => OMA.aux_rough P hP _ (hne i hi) q hq (hmem q hq hqk)
  have key : ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1), i < j →
      Nat.Coprime ((n - i) / (∏ p ∈ P, p ^ (n - i).factorization p))
        ((n - j) / (∏ p ∈ P, p ^ (n - j).factorization p)) := by
    intro i hi j hj hij
    by_contra hcon
    obtain ⟨q, hq, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcon
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have h3 : q ∣ (n - i) - (n - j) := Nat.dvd_sub (h1.trans (hcd i hi)) (h2.trans (hcd j hj))
    have e : (n - i) - (n - j) = j - i := by omega
    rw [e] at h3
    have hle := Nat.le_of_dvd (by omega) h3
    exact hrough i hi q hq (by omega) h1
  have hcop : ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1), i ≠ j →
      Nat.Coprime ((n - i) / (∏ p ∈ P, p ^ (n - i).factorization p))
        ((n - j) / (∏ p ∈ P, p ^ (n - j).factorization p)) := by
    intro i hi j hj hij
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i hi j hj h
    · exact (key j hj i hi h).symm
  have hsplit : n.descFactorial (k + 1) =
      (∏ i ∈ Finset.range (k + 1), ∏ p ∈ P, p ^ (n - i).factorization p) *
      (∏ i ∈ Finset.range (k + 1), (n - i) / (∏ p ∈ P, p ^ (n - i).factorization p)) := by
    rw [Nat.descFactorial_eq_prod_range, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i hi => (Nat.mul_div_cancel' (hSd i hi)).symm)
  refine ⟨fun i hi => ⟨hSd i hi, hrough i hi⟩, hcop, ?_⟩
  constructor
  · intro hdvd
    refine ⟨(Dvd.intro _ hsplit.symm).trans hdvd, fun i hi => ?_⟩
    refine ((hcd i hi).trans ?_).trans hdvd
    rw [Nat.descFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem _ hi
  · rintro ⟨h1, h2⟩
    rw [hsplit]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ h1 (OMA.aux_prod_dvd_cop _ _ _ hcop h2)
    rw [Nat.coprime_prod_left_iff]
    intro i hi
    rw [Nat.coprime_prod_right_iff]
    intro j hj
    by_contra hcon
    obtain ⟨q, hq, hq1, hq2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcon
    have hqP := OMA.aux_smooth_prime_mem P hP _ q hq hq1
    exact hrough j hj q hq (hPle q hqP) hq2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R39.H1 := OMA.aux_main
