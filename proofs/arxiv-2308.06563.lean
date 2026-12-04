import OMAStatements.S_arxiv_2308_06563

open OMA.S_arxiv_2308_06563

private lemma sylvester_ge_two : ∀ n : ℕ, 2 ≤ sylvester n
  | 0 => le_rfl
  | n + 1 => by
    have h := sylvester_ge_two n
    change 2 ≤ sylvester n * (sylvester n - 1) + 1
    have h1 : 1 ≤ sylvester n - 1 := by omega
    have h2 : 2 ≤ sylvester n * (sylvester n - 1) := by nlinarith
    omega

private lemma sylvester_ge_three {n : ℕ} (hn : 1 ≤ n) : 3 ≤ sylvester n := by
  cases n with
  | zero => omega
  | succ k =>
    have h := sylvester_ge_two k
    change 3 ≤ sylvester k * (sylvester k - 1) + 1
    have h1 : 1 ≤ sylvester k - 1 := by omega
    nlinarith

private lemma sylvester_eq_prod_add_one :
    ∀ n : ℕ, sylvester n = (∏ i ∈ Finset.range n, sylvester i) + 1
  | 0 => rfl
  | n + 1 => by
    rw [Finset.prod_range_succ]
    have ih := sylvester_eq_prod_add_one n
    have hsub : sylvester n - 1 = ∏ i ∈ Finset.range n, sylvester i := by omega
    change sylvester n * (sylvester n - 1) + 1 = (∏ i ∈ Finset.range n, sylvester i) * sylvester n + 1
    rw [hsub, mul_comm]

private lemma sylvester_dvd_sub_one {n i : ℕ} (hi : i < n) :
    sylvester i ∣ sylvester n - 1 := by
  have h := sylvester_eq_prod_add_one n
  have hsub : sylvester n - 1 = ∏ k ∈ Finset.range n, sylvester k := by omega
  rw [hsub]
  exact Finset.dvd_prod_of_mem sylvester (Finset.mem_range.mpr hi)

private lemma sum_sylvester_div :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, (sylvester n - 1) / sylvester i = sylvester n - 2
  | 0 => rfl
  | n + 1 => by
    rw [Finset.sum_range_succ]
    have hge : 2 ≤ sylvester n := sylvester_ge_two n
    have hstep : sylvester (n + 1) - 1 = sylvester n * (sylvester n - 1) := by
      change sylvester n * (sylvester n - 1) + 1 - 1 = sylvester n * (sylvester n - 1)
      exact Nat.add_sub_cancel _ 1
    have hlast : (sylvester (n + 1) - 1) / sylvester n = sylvester n - 1 := by
      rw [hstep]
      exact Nat.mul_div_cancel_left (sylvester n - 1) (by omega)
    have hprev :
        ∑ i ∈ Finset.range n, (sylvester (n + 1) - 1) / sylvester i =
          sylvester n * ∑ i ∈ Finset.range n, (sylvester n - 1) / sylvester i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hstep]
      exact Nat.mul_div_assoc (sylvester n) (sylvester_dvd_sub_one (Finset.mem_range.mp hi))
    rw [hprev, hlast, sum_sylvester_div n]
    have hmul : sylvester n * (sylvester n - 2) + sylvester n = sylvester n * (sylvester n - 1) := by
      have h1 : sylvester n - 2 + 1 = sylvester n - 1 := by omega
      calc
        sylvester n * (sylvester n - 2) + sylvester n
            = sylvester n * (sylvester n - 2 + 1) := by ring
        _ = sylvester n * (sylvester n - 1) := by rw [h1]
    have hge2 : 1 ≤ sylvester (n + 1) - 1 := by
      rw [hstep]
      nlinarith
    omega

private lemma sum_inv_sylvester :
    ∀ n : ℕ, (∑ i ∈ Finset.range n, (1 : ℚ) / sylvester i) = 1 - 1 / ((sylvester n : ℚ) - 1)
  | 0 => by
    simp [sylvester]
    norm_num
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_inv_sylvester n]
    have hge : 2 ≤ sylvester n := sylvester_ge_two n
    have hs_pos : (sylvester n : ℚ) ≠ 0 := by
      exact_mod_cast (by omega : sylvester n ≠ 0)
    have hs1_ne : (sylvester n : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ sylvester n := by exact_mod_cast hge
      linarith
    have hnext : (sylvester (n + 1) : ℚ) - 1 = (sylvester n : ℚ) * ((sylvester n : ℚ) - 1) := by
      have hnat : sylvester (n + 1) - 1 = sylvester n * (sylvester n - 1) := by
        change sylvester n * (sylvester n - 1) + 1 - 1 = sylvester n * (sylvester n - 1)
        exact Nat.add_sub_cancel _ 1
      have hge1 : 1 ≤ sylvester (n + 1) := by
        have := sylvester_ge_two (n + 1); omega
      have hq : ((sylvester (n + 1) - 1 : ℕ) : ℚ) = ((sylvester n * (sylvester n - 1) : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub hge1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ sylvester n)] at hq
      simpa using hq
    rw [hnext]
    field_simp [hs_pos, hs1_ne]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_06563.main := by
  refine ⟨sylvester_eq_prod_add_one, sum_inv_sylvester, ?_, ?_, by decide, by decide, by decide⟩
  · intro n hn
    have hge := sylvester_ge_two n
    have h1 : ∀ i < n, sylvester i ∣ h39 n := fun i hi => sylvester_dvd_sub_one hi
    have h2 : ∀ i ≤ n, w39 n i ∣ h39 n := by
      intro i _
      dsimp only [w39]
      split_ifs with hi
      · exact Nat.div_dvd_of_dvd (h1 i hi)
      · exact one_dvd _
    have hsum_pref : ∑ i ∈ Finset.range n, w39 n i = h39 n - 1 := by
      have heq : ∑ i ∈ Finset.range n, w39 n i = ∑ i ∈ Finset.range n, (sylvester n - 1) / sylvester i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        dsimp only [w39, h39]
        rw [if_pos (Finset.mem_range.mp hi)]
      rw [heq, sum_sylvester_div n]
      dsimp only [h39]
      omega
    have h3 : ∑ i ∈ Finset.range (n + 1), w39 n i = h39 n := by
      rw [Finset.sum_range_succ, hsum_pref]
      have hwn : w39 n n = 1 := by dsimp only [w39]; rw [if_neg (by omega)]
      rw [hwn]
      dsimp only [h39]
      omega
    have h4 : ∀ j ≤ n, ((Finset.range (n + 1)).erase j).gcd (w39 n) = 1 := by
      intro j hj
      set g := ((Finset.range (n + 1)).erase j).gcd (w39 n)
      apply Nat.eq_one_of_dvd_one
      by_cases hjn : j = n
      · subst j
        have herase : (Finset.range (n + 1)).erase n = Finset.range n := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_range]
          omega
        have hg_dvd_sum : g ∣ h39 n - 1 := by
          rw [← hsum_pref]
          refine Finset.dvd_sum fun i hi => ?_
          exact Finset.gcd_dvd (by rw [herase]; exact hi)
        have hg_dvd_h : g ∣ h39 n := by
          have h0mem : 0 ∈ (Finset.range (n + 1)).erase n := by
            rw [herase]
            exact Finset.mem_range.mpr (by omega)
          exact (Finset.gcd_dvd h0mem).trans (h2 0 (by omega))
        have h1eq : h39 n - (h39 n - 1) = 1 := by dsimp only [h39]; omega
        rw [← h1eq]
        exact Nat.dvd_sub hg_dvd_h hg_dvd_sum
      · have hnmem : n ∈ (Finset.range (n + 1)).erase j :=
          Finset.mem_erase.mpr ⟨Ne.symm hjn, Finset.mem_range.mpr (by omega)⟩
        have hwn : w39 n n = 1 := by dsimp only [w39]; rw [if_neg (by omega)]
        rw [← hwn]
        exact Finset.gcd_dvd hnmem
    exact ⟨h1, h2, h3, h4⟩
  · intro n hn
    have hge3 : 3 ≤ sylvester (n - 1) := sylvester_ge_three (by omega)
    have h1 : ∀ i, i + 2 ≤ n → sylvester i ∣ h32 n := by
      intro i hi
      dsimp only [h32]
      exact dvd_mul_of_dvd_left (sylvester_dvd_sub_one (by omega)) _
    have h2 : ∀ i < n, w32 n i ∣ h32 n := by
      intro i hi
      dsimp only [w32]
      split_ifs with h1' h2'
      · exact Nat.div_dvd_of_dvd (h1 i h1')
      · dsimp only [h32]
        exact dvd_mul_right _ _
      · omega
    have h4 : ∑ i ∈ Finset.range (n - 1), w32 n i =
        (2 * sylvester (n - 1) - 3) * (sylvester (n - 1) - 2) := by
      have hpref : ∑ i ∈ Finset.range (n - 1), w32 n i =
          (2 * sylvester (n - 1) - 3) *
            ∑ i ∈ Finset.range (n - 1), (sylvester (n - 1) - 1) / sylvester i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hilt : i < n - 1 := Finset.mem_range.mp hi
        dsimp only [w32, h32]
        rw [if_pos (by omega), mul_comm (sylvester (n - 1) - 1)]
        exact Nat.mul_div_assoc (2 * sylvester (n - 1) - 3) (sylvester_dvd_sub_one hilt)
      rw [hpref, sum_sylvester_div (n - 1)]
    have h3 : ∑ i ∈ Finset.range (n + 1), w32 n i = h32 n := by
      have hsplit : n + 1 = (n - 1) + 2 := by omega
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, h4]
      have hwa : w32 n (n - 1) = sylvester (n - 1) - 1 := by
        dsimp only [w32]
        rw [if_neg (by omega), if_pos (by omega)]
      have hwb : w32 n (n - 1 + 1) = sylvester (n - 1) - 2 := by
        dsimp only [w32]
        rw [if_neg (by omega), if_neg (by omega)]
      rw [hwa, hwb]
      dsimp only [h32]
      zify [show 1 ≤ sylvester (n - 1) by omega, show 2 ≤ sylvester (n - 1) by omega,
        show 3 ≤ 2 * sylvester (n - 1) by omega]
      ring
    have h5 : ∀ j ≤ n, ((Finset.range (n + 1)).erase j).gcd (w32 n) = 1 := by
      intro j hj
      set g := ((Finset.range (n + 1)).erase j).gcd (w32 n)
      apply Nat.eq_one_of_dvd_one
      have hwa : w32 n (n - 1) = sylvester (n - 1) - 1 := by
        dsimp only [w32]; rw [if_neg (by omega), if_pos (by omega)]
      have hwb : w32 n n = sylvester (n - 1) - 2 := by
        dsimp only [w32]; rw [if_neg (by omega), if_neg (by omega)]
      by_cases hjn : j = n
      · subst j
        have herase : (Finset.range (n + 1)).erase n = Finset.range n := by
          ext i; simp only [Finset.mem_erase, Finset.mem_range]; omega
        have hg_dvd_a : g ∣ sylvester (n - 1) - 1 := by
          rw [← hwa]
          exact Finset.gcd_dvd (by rw [herase]; exact Finset.mem_range.mpr (by omega))
        have hg_dvd_h : g ∣ h32 n := by
          dsimp only [h32]
          exact dvd_mul_of_dvd_left hg_dvd_a _
        have hsum_n : ∑ i ∈ Finset.range n, w32 n i = h32 n - (sylvester (n - 1) - 2) := by
          have h := h3
          rw [Finset.sum_range_succ, hwb] at h
          omega
        have hg_dvd_sub : g ∣ h32 n - (sylvester (n - 1) - 2) := by
          rw [← hsum_n]
          refine Finset.dvd_sum fun i hi => ?_
          exact Finset.gcd_dvd (by rw [herase]; exact hi)
        have hle_h : sylvester (n - 1) - 2 ≤ h32 n := by
          dsimp only [h32]
          have h1' : 1 ≤ 2 * sylvester (n - 1) - 3 := by omega
          have h2' : sylvester (n - 1) - 2 ≤ sylvester (n - 1) - 1 := by omega
          nlinarith
        have hg_dvd_b : g ∣ sylvester (n - 1) - 2 := by
          have heq : h32 n - (h32 n - (sylvester (n - 1) - 2)) = sylvester (n - 1) - 2 := by omega
          rw [← heq]
          exact Nat.dvd_sub hg_dvd_h hg_dvd_sub
        have h1eq : (sylvester (n - 1) - 1) - (sylvester (n - 1) - 2) = 1 := by omega
        rw [← h1eq]
        exact Nat.dvd_sub hg_dvd_a hg_dvd_b
      · by_cases hjm : j = n - 1
        · subst hjm
          have hnmem : n ∈ (Finset.range (n + 1)).erase (n - 1) :=
            Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
          have h0mem : 0 ∈ (Finset.range (n + 1)).erase (n - 1) :=
            Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
          have hg_dvd_b : g ∣ sylvester (n - 1) - 2 := by
            rw [← hwb]; exact Finset.gcd_dvd hnmem
          have hg_dvd_h : g ∣ h32 n := (Finset.gcd_dvd h0mem).trans (h2 0 (by omega))
          set k := sylvester (n - 1) - 2
          have hh_eq : h32 n = k * (2 * k + 3) + 1 := by
            dsimp only [h32]
            zify [show 1 ≤ sylvester (n - 1) by omega, show 2 ≤ sylvester (n - 1) by omega,
              show 3 ≤ 2 * sylvester (n - 1) by omega]
            dsimp only [k]
            zify [show 2 ≤ sylvester (n - 1) by omega]
            ring
          have h1eq : h32 n - k * (2 * k + 3) = 1 := by omega
          rw [← h1eq]
          exact Nat.dvd_sub hg_dvd_h (dvd_mul_of_dvd_left hg_dvd_b _)
        · have hnmem : n ∈ (Finset.range (n + 1)).erase j :=
            Finset.mem_erase.mpr ⟨Ne.symm hjn, Finset.mem_range.mpr (by omega)⟩
          have hmmem : n - 1 ∈ (Finset.range (n + 1)).erase j :=
            Finset.mem_erase.mpr ⟨Ne.symm hjm, Finset.mem_range.mpr (by omega)⟩
          have hg_dvd_a : g ∣ sylvester (n - 1) - 1 := by rw [← hwa]; exact Finset.gcd_dvd hmmem
          have hg_dvd_b : g ∣ sylvester (n - 1) - 2 := by rw [← hwb]; exact Finset.gcd_dvd hnmem
          have h1eq : (sylvester (n - 1) - 1) - (sylvester (n - 1) - 2) = 1 := by omega
          rw [← h1eq]
          exact Nat.dvd_sub hg_dvd_a hg_dvd_b
    exact ⟨h1, h2, h3, h4, h5⟩
