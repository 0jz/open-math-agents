import OMAReductions.R_Erdos396_erdos_396_R40

theorem OMA.aux_carry_iff (P a n : ℕ) (hP : 0 < P) (ha : a ≤ n) :
    (P ≤ a % P + (n - a) % P) ↔ n % P < a % P := by
  have hx : a % P < P := Nat.mod_lt a hP
  have hy : (n - a) % P < P := Nat.mod_lt (n - a) hP
  have hn : n % P = (a % P + (n - a) % P) % P := by
    conv_lhs => rw [show n = a + (n - a) by omega, Nat.add_mod]
  by_cases h : P ≤ a % P + (n - a) % P
  · have e : (a % P + (n - a) % P) % P = a % P + (n - a) % P - P := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro _; omega
    · intro _; exact h
  · have e : (a % P + (n - a) % P) % P = a % P + (n - a) % P := Nat.mod_eq_of_lt (by omega)
    constructor
    · intro h'; exact absurd h' h
    · intro h'; omega

theorem OMA.aux_choose_val (p k n : ℕ) [hp : Fact p.Prime] (hkn : k < n) :
    padicValNat p (n.choose (k + 1)) =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun j => n % p ^ j < (k + 1) % p ^ j)).card := by
  have l1 : Nat.log p n < Nat.log p (2 * n) + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  rw [padicValNat_choose (by omega : k + 1 ≤ n) l1]
  congr 1
  apply Finset.filter_congr
  intro j _
  exact OMA.aux_carry_iff (p ^ j) (k + 1) n (pow_pos hp.out.pos j) (by omega)

theorem OMA.aux_cb_val (p n : ℕ) [hp : Fact p.Prime] :
    padicValNat p n.centralBinom =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have e1 : 2 * n - n = n := by omega
  rw [Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : n ≤ 2 * n) (Nat.lt_add_one _), e1]
  congr 1
  apply Finset.filter_congr
  intro j _
  rw [two_mul]

theorem OMA.aux_desc_big (p k n : ℕ) [hp : Fact p.Prime] (hkn : k < n) (hbig : 2 * (k + 1) ≤ p) :
    padicValNat p (n.descFactorial (k + 1)) =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => n % p ^ j < k + 1)).card := by
  have hnd : ¬ p ∣ (k + 1).factorial := fun h => by
    have := (Nat.Prime.dvd_factorial hp.out).mp h
    omega
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.choose_pos (by omega)).ne',
    padicValNat.eq_zero_of_not_dvd hnd, zero_add, OMA.aux_choose_val p k n hkn]
  congr 1
  apply Finset.filter_congr
  intro j hj
  have hj1 := (Finset.mem_Ico.mp hj).1
  have hle : p ≤ p ^ j := Nat.le_self_pow (by omega) p
  rw [Nat.mod_eq_of_lt (by omega : k + 1 < p ^ j)]

theorem OMA.aux_sum_le_log (p k n : ℕ) [hp : Fact p.Prime] (hkn : k < n) (hbig : 2 * (k + 1) ≤ p) :
    padicValNat p (n.descFactorial (k + 1)) + padicValNat p n.centralBinom ≤ Nat.log p (2 * n) := by
  rw [OMA.aux_desc_big p k n hkn hbig, OMA.aux_cb_val p n]
  have hdisj : Disjoint ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => n % p ^ j < k + 1))
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    rw [Finset.mem_filter] at h1 h2
    have hj1 := (Finset.mem_Ico.mp h1.1).1
    have hle : p ≤ p ^ j := Nat.le_self_pow (by omega) p
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  have hsub : ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => n % p ^ j < k + 1)) ∪
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))) ⊆
      Finset.Ico 1 (Nat.log p (2 * n) + 1) :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have := Finset.card_le_card hsub
  rw [Nat.card_Ico] at this
  omega

theorem OMA.aux_main : (∀ k n p : ℕ, k < n → p.Prime →
    (n.choose (k + 1)).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun j => n % p ^ j < (k + 1) % p ^ j)).card) ∧
  (∀ k n p : ℕ, k < n → p.Prime → 2 * (k + 1) ≤ p →
    (n.descFactorial (k + 1)).factorization p + (n.centralBinom).factorization p ≤
      Nat.log p (2 * n) ∧
    ((n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p →
      p ^ (2 * (n.descFactorial (k + 1)).factorization p) ≤ 2 * n)) ∧
  (∀ k n : ℕ, k < n →
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ((∀ p : ℕ, p.Prime → p < 2 * (k + 1) →
          (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
        ∀ p : ℕ, p.Prime → 2 * (k + 1) ≤ p →
          ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
            (fun j => n % p ^ j < k + 1)).card ≤
            ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
              (fun j => p ^ j ≤ 2 * (n % p ^ j))).card))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k n p hkn hp
    have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp]
    exact OMA.aux_choose_val p k n hkn
  · intro k n p hkn hp hbig
    have : Fact p.Prime := ⟨hp⟩
    have hs := OMA.aux_sum_le_log p k n hkn hbig
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    refine ⟨hs, fun hle => ?_⟩
    have h1 : p ^ (2 * padicValNat p (n.descFactorial (k + 1))) ≤ p ^ Nat.log p (2 * n) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    exact le_trans h1 (Nat.pow_log_le_self p (by omega))
  · intro k n hkn
    have hd0 : n.descFactorial (k + 1) ≠ 0 := by
      have := Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega : ¬ n < k + 1)
      exact this
    rw [← Nat.factorization_prime_le_iff_dvd hd0 (Nat.centralBinom_ne_zero n)]
    constructor
    · intro h
      refine ⟨fun p hp _ => h p hp, fun p hp hbig => ?_⟩
      have : Fact p.Prime := ⟨hp⟩
      have := h p hp
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, OMA.aux_desc_big p k n hkn hbig,
        OMA.aux_cb_val p n] at this
      exact this
    · rintro ⟨h1, h2⟩ p hp
      have : Fact p.Prime := ⟨hp⟩
      rcases Nat.lt_or_ge p (2 * (k + 1)) with hlt | hbig
      · exact h1 p hp hlt
      · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, OMA.aux_desc_big p k n hkn hbig,
          OMA.aux_cb_val p n]
        exact h2 p hp hbig

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R40.H1 := OMA.aux_main
