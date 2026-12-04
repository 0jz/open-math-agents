import OMAStatements.S_arxiv_2411_07564

open OMA.S_arxiv_2411_07564

private lemma div_gamma_add_one (z : ℝ) : z / Real.Gamma (z + 1) = 1 / Real.Gamma z := by
  by_cases hz : z = 0
  · subst hz
    simp [Real.Gamma_zero]
  · rw [Real.Gamma_add_one hz]
    by_cases hgz : Real.Gamma z = 0
    · simp [hgz]
    · field_simp [hz, hgz]

private lemma gamma_le_gamma_add_nat (z : ℝ) (hz : 1 ≤ z) :
    ∀ j : ℕ, Real.Gamma z ≤ Real.Gamma (z + j)
  | 0 => by simp
  | j + 1 => by
    have ih := gamma_le_gamma_add_nat z hz j
    have hpos : 0 < Real.Gamma (z + j) := Real.Gamma_pos_of_pos (by positivity)
    have hge1 : 1 ≤ z + j := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hstep : Real.Gamma (z + (j + 1 : ℕ)) = (z + j) * Real.Gamma (z + j) := by
      have heq : z + ((j + 1 : ℕ) : ℝ) = (z + j) + 1 := by push_cast; ring
      rw [heq, Real.Gamma_add_one (by linarith)]
    rw [hstep]
    nlinarith

private lemma summable_bessel_term (s m y : ℝ) (hs : |s| ≤ 1) :
    Summable fun k : ℕ =>
      s ^ k / ((k.factorial : ℝ) * Real.Gamma (m + k + 1)) * y ^ (2 * k) := by
  let N : ℕ := Int.toNat (Int.ceil (-m)) + 1
  have hN1 : 1 ≤ m + N + 1 := by
    have hceil : -m ≤ (Int.ceil (-m) : ℝ) := Int.le_ceil (-m)
    have hto : (Int.ceil (-m) : ℝ) ≤ (Int.toNat (Int.ceil (-m)) : ℝ) := by
      exact_mod_cast Int.self_le_toNat (Int.ceil (-m))
    have hNcast : (N : ℝ) = (Int.toNat (Int.ceil (-m)) : ℝ) + 1 := by
      dsimp only [N]; push_cast; ring
    linarith
  set c : ℝ := Real.Gamma (m + N + 1)
  have hc_pos : 0 < c := Real.Gamma_pos_of_pos (by linarith)
  have hdom : Summable fun k : ℕ => c⁻¹ * ((y ^ 2) ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (y ^ 2)).mul_left c⁻¹
  refine Summable.of_norm_bounded_eventually_nat hdom ?_
  filter_upwards [Filter.eventually_ge_atTop N] with k hk
  have hge_c : c ≤ Real.Gamma (m + k + 1) := by
    have heq : m + (k : ℝ) + 1 = (m + (N : ℝ) + 1) + ((k - N : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk]
      ring
    rw [heq]
    exact gamma_le_gamma_add_nat (m + N + 1) hN1 (k - N)
  have hg_pos : 0 < Real.Gamma (m + k + 1) := lt_of_lt_of_le hc_pos hge_c
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul, abs_of_pos hfac_pos,
    abs_of_pos hg_pos, pow_mul, abs_of_nonneg (pow_nonneg (sq_nonneg y) k)]
  have hs_le : |s| ^ k ≤ 1 := by
    calc
      |s| ^ k ≤ 1 ^ k := pow_le_pow_left₀ (abs_nonneg s) hs k
      _ = 1 := one_pow k
  have hden_le : (k.factorial : ℝ) * c ≤ (k.factorial : ℝ) * Real.Gamma (m + k + 1) :=
    mul_le_mul_of_nonneg_left hge_c hfac_pos.le
  have hdiv_le : |s| ^ k / ((k.factorial : ℝ) * Real.Gamma (m + k + 1)) ≤
      1 / ((k.factorial : ℝ) * c) := by
    calc
      |s| ^ k / ((k.factorial : ℝ) * Real.Gamma (m + k + 1))
          ≤ 1 / ((k.factorial : ℝ) * Real.Gamma (m + k + 1)) :=
        div_le_div_of_nonneg_right hs_le (mul_pos hfac_pos hg_pos).le
      _ ≤ 1 / ((k.factorial : ℝ) * c) :=
        one_div_le_one_div_of_le (mul_pos hfac_pos hc_pos) hden_le
  calc
    |s| ^ k / ((k.factorial : ℝ) * Real.Gamma (m + k + 1)) * (y ^ 2) ^ k
        ≤ 1 / ((k.factorial : ℝ) * c) * (y ^ 2) ^ k :=
      mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg (sq_nonneg y) k)
    _ = c⁻¹ * ((y ^ 2) ^ k / (k.factorial : ℝ)) := by ring

private lemma besselJ_rec (m x : ℝ) (hx : 0 < x) :
    besselJ (m + 1) x = 2 * m / x * besselJ m x - besselJ (m - 1) x := by
  set y : ℝ := x / 2
  have hy : 0 < y := by positivity
  have hxy : 2 * m / x = m / y := by
    dsimp only [y]; field_simp [hx.ne']
  have hsum_m1 : Summable fun k : ℕ =>
      (-1 : ℝ) ^ k / ((k.factorial : ℝ) * Real.Gamma ((m - 1) + k + 1)) * y ^ (2 * k) :=
    summable_bessel_term (-1) (m - 1) y (by norm_num)
  have hsum_m : Summable fun k : ℕ =>
      (-1 : ℝ) ^ k / ((k.factorial : ℝ) * Real.Gamma (m + k + 1)) * y ^ (2 * k) :=
    summable_bessel_term (-1) m y (by norm_num)
  have hsum_p1 : Summable fun k : ℕ =>
      (-1 : ℝ) ^ k / ((k.factorial : ℝ) * Real.Gamma ((m + 1) + k + 1)) * y ^ (2 * k) :=
    summable_bessel_term (-1) (m + 1) y (by norm_num)
  have hsum_m1_shift : Summable fun j : ℕ =>
      (-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma (m + j + 1)) * y ^ (2 * (j + 1)) := by
    have h := (summable_nat_add_iff 1).mpr hsum_m1
    refine h.congr fun j => ?_
    have heq : (m - 1) + ((j + 1 : ℕ) : ℝ) + 1 = m + (j : ℝ) + 1 := by push_cast; ring
    rw [heq]
  have hsum_m_shift : Summable fun j : ℕ =>
      (-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma (m + (j + 1 : ℕ) + 1)) * y ^ (2 * (j + 1)) :=
    (summable_nat_add_iff 1).mpr hsum_m
  have hm1_split :
      (∑' k : ℕ, (-1 : ℝ) ^ k / ((k.factorial : ℝ) * Real.Gamma ((m - 1) + k + 1)) * y ^ (2 * k)) =
      1 / Real.Gamma m +
      ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma (m + j + 1)) * y ^ (2 * (j + 1)) := by
    rw [hsum_m1.tsum_eq_zero_add]
    congr 1
    · simp [sub_add_cancel]
    · refine tsum_congr fun j => ?_
      have heq : (m - 1) + ((j + 1 : ℕ) : ℝ) + 1 = m + (j : ℝ) + 1 := by push_cast; ring
      rw [heq]
  have hm_split :
      (∑' k : ℕ, (-1 : ℝ) ^ k / ((k.factorial : ℝ) * Real.Gamma (m + k + 1)) * y ^ (2 * k)) =
      1 / Real.Gamma (m + 1) +
      ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma (m + (j + 1 : ℕ) + 1)) * y ^ (2 * (j + 1)) := by
    rw [hsum_m.tsum_eq_zero_add]
    simp
  have hterm : ∀ j : ℕ,
      y ^ 2 * ((-1 : ℝ) ^ j / ((j.factorial : ℝ) * Real.Gamma ((m + 1) + j + 1)) * y ^ (2 * j)) =
      m * ((-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma (m + (j + 1 : ℕ) + 1)) * y ^ (2 * (j + 1))) -
      ((-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma (m + j + 1)) * y ^ (2 * (j + 1))) := by
    intro j
    have hg : (m + j + 1) / Real.Gamma ((m + j + 1) + 1) = 1 / Real.Gamma (m + j + 1) :=
      div_gamma_add_one (m + j + 1)
    have hg1 : (m + 1) + (j : ℝ) + 1 = (m + (j : ℝ) + 1) + 1 := by ring
    have hg2 : m + ((j + 1 : ℕ) : ℝ) + 1 = (m + (j : ℝ) + 1) + 1 := by push_cast; ring
    have hfac : (((j + 1).factorial : ℕ) : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_ne : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [hg1, hg2, hfac]
    have hpow_y : y ^ (2 * (j + 1)) = y ^ 2 * y ^ (2 * j) := by
      rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]
    have hpow_neg : (-1 : ℝ) ^ (j + 1) = - ((-1 : ℝ) ^ j) := by
      rw [pow_succ]; ring
    rw [hpow_y, hpow_neg]
    have hkey :
        1 / ((j.factorial : ℝ) * Real.Gamma (m + j + 1 + 1)) =
        - (m / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1 + 1))) +
        1 / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1)) := by
      by_cases hgz : Real.Gamma (m + j + 1 + 1) = 0
      · have hgz0 : Real.Gamma (m + j + 1) = 0 := by
          rw [hgz, div_zero] at hg
          have h1 : (Real.Gamma (m + j + 1))⁻¹ = 0 := by simpa [one_div] using hg.symm
          exact inv_eq_zero.mp h1
        simp [hgz, hgz0]
      · have h1 :
            1 / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1)) =
            (m + j + 1) / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1 + 1)) := by
          calc
            1 / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1))
                = (1 / (((j : ℝ) + 1) * (j.factorial : ℝ))) * (1 / Real.Gamma (m + j + 1)) := by
              rw [one_div_mul_one_div]
            _ = (1 / (((j : ℝ) + 1) * (j.factorial : ℝ))) * ((m + j + 1) / Real.Gamma (m + j + 1 + 1)) := by
              rw [← hg]
            _ = (m + j + 1) / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1 + 1)) := by
              rw [div_mul_div_comm, one_mul]
        rw [h1]
        field_simp [hfac_ne, hj1_ne, hgz]
        ring
    calc
      y ^ 2 * ((-1 : ℝ) ^ j / ((j.factorial : ℝ) * Real.Gamma (m + j + 1 + 1)) * y ^ (2 * j))
          = y ^ 2 * y ^ (2 * j) * (-1 : ℝ) ^ j * (1 / ((j.factorial : ℝ) * Real.Gamma (m + j + 1 + 1))) := by ring
      _ = y ^ 2 * y ^ (2 * j) * (-1 : ℝ) ^ j *
            (- (m / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1 + 1))) +
            1 / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1))) := by rw [hkey]
      _ = m * (-(-1 : ℝ) ^ j / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1 + 1)) * (y ^ 2 * y ^ (2 * j))) -
          -(-1 : ℝ) ^ j / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1)) * (y ^ 2 * y ^ (2 * j)) := by ring
  have htsum_eq :
      y ^ 2 * (∑' j : ℕ, (-1 : ℝ) ^ j / ((j.factorial : ℝ) * Real.Gamma ((m + 1) + j + 1)) * y ^ (2 * j)) =
      m * (∑' j : ℕ, (-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma (m + (j + 1 : ℕ) + 1)) * y ^ (2 * (j + 1))) -
      (∑' j : ℕ, (-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma (m + j + 1)) * y ^ (2 * (j + 1))) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hsum_m_shift.mul_left m).tsum_sub hsum_m1_shift]
    exact tsum_congr hterm
  dsimp only [besselJ]
  rw [hxy]
  change y ^ (m + 1) * _ = m / y * (y ^ m * _) - y ^ (m - 1) * _
  rw [hm_split, hm1_split]
  have hp1 : y ^ (m + 1) = y ^ (m - 1) * y ^ 2 := by
    rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy]
    congr 1; push_cast; ring
  have hpm : m / y * y ^ m = y ^ (m - 1) * m := by
    have h1 : y ^ m = y ^ (m - 1) * y ^ (1 : ℝ) := by
      rw [← Real.rpow_add hy]; congr 1; ring
    rw [h1, Real.rpow_one]
    field_simp [hy.ne']
  have h0 : m * (1 / Real.Gamma (m + 1)) - 1 / Real.Gamma m = 0 := by
    have h := div_gamma_add_one m
    linarith [show m * (1 / Real.Gamma (m + 1)) = m / Real.Gamma (m + 1) by ring]
  calc
    y ^ (m + 1) * ∑' k : ℕ, (-1 : ℝ) ^ k / ((k.factorial : ℝ) * Real.Gamma (m + 1 + k + 1)) * y ^ (2 * k)
        = y ^ (m - 1) * (y ^ 2 * ∑' k : ℕ, (-1 : ℝ) ^ k / ((k.factorial : ℝ) * Real.Gamma (m + 1 + k + 1)) * y ^ (2 * k)) := by
      rw [hp1, mul_assoc]
    _ = y ^ (m - 1) * (m * (∑' j : ℕ, (-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma (m + (j + 1 : ℕ) + 1)) * y ^ (2 * (j + 1))) -
          (∑' j : ℕ, (-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma (m + j + 1)) * y ^ (2 * (j + 1)))) := by
      rw [htsum_eq]
    _ = y ^ (m - 1) * m * (1 / Real.Gamma (m + 1) +
          ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma (m + (j + 1 : ℕ) + 1)) * y ^ (2 * (j + 1))) -
        y ^ (m - 1) * (1 / Real.Gamma m +
          ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma (m + j + 1)) * y ^ (2 * (j + 1))) := by
      have : y ^ (m - 1) * (m * (1 / Real.Gamma (m + 1)) - 1 / Real.Gamma m) = 0 := by rw [h0, mul_zero]
      linarith
    _ = m / y * (y ^ m * (1 / Real.Gamma (m + 1) +
          ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma (m + (j + 1 : ℕ) + 1)) * y ^ (2 * (j + 1)))) -
        y ^ (m - 1) * (1 / Real.Gamma m +
          ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma (m + j + 1)) * y ^ (2 * (j + 1))) := by
      rw [← mul_assoc, hpm]

private lemma besselI_rec (m x : ℝ) (hx : 0 < x) :
    besselI (m + 1) x = -(2 * m / x) * besselI m x + besselI (m - 1) x := by
  set y : ℝ := x / 2
  have hy : 0 < y := by positivity
  have hxy : 2 * m / x = m / y := by
    dsimp only [y]; field_simp [hx.ne']
  have hsum_m1 : Summable fun k : ℕ =>
      1 / ((k.factorial : ℝ) * Real.Gamma ((m - 1) + k + 1)) * y ^ (2 * k) := by
    simpa using summable_bessel_term 1 (m - 1) y (by norm_num)
  have hsum_m : Summable fun k : ℕ =>
      1 / ((k.factorial : ℝ) * Real.Gamma (m + k + 1)) * y ^ (2 * k) := by
    simpa using summable_bessel_term 1 m y (by norm_num)
  have hsum_m1_shift : Summable fun j : ℕ =>
      1 / (((j + 1).factorial : ℝ) * Real.Gamma (m + j + 1)) * y ^ (2 * (j + 1)) := by
    have h := (summable_nat_add_iff 1).mpr hsum_m1
    refine h.congr fun j => ?_
    have heq : (m - 1) + ((j + 1 : ℕ) : ℝ) + 1 = m + (j : ℝ) + 1 := by push_cast; ring
    rw [heq]
  have hsum_m_shift : Summable fun j : ℕ =>
      1 / (((j + 1).factorial : ℝ) * Real.Gamma (m + (j + 1 : ℕ) + 1)) * y ^ (2 * (j + 1)) :=
    (summable_nat_add_iff 1).mpr hsum_m
  have hm1_split :
      (∑' k : ℕ, 1 / ((k.factorial : ℝ) * Real.Gamma ((m - 1) + k + 1)) * y ^ (2 * k)) =
      1 / Real.Gamma m +
      ∑' j : ℕ, 1 / (((j + 1).factorial : ℝ) * Real.Gamma (m + j + 1)) * y ^ (2 * (j + 1)) := by
    rw [hsum_m1.tsum_eq_zero_add]
    congr 1
    · simp [sub_add_cancel]
    · refine tsum_congr fun j => ?_
      have heq : (m - 1) + ((j + 1 : ℕ) : ℝ) + 1 = m + (j : ℝ) + 1 := by push_cast; ring
      rw [heq]
  have hm_split :
      (∑' k : ℕ, 1 / ((k.factorial : ℝ) * Real.Gamma (m + k + 1)) * y ^ (2 * k)) =
      1 / Real.Gamma (m + 1) +
      ∑' j : ℕ, 1 / (((j + 1).factorial : ℝ) * Real.Gamma (m + (j + 1 : ℕ) + 1)) * y ^ (2 * (j + 1)) := by
    rw [hsum_m.tsum_eq_zero_add]
    simp
  have hterm : ∀ j : ℕ,
      y ^ 2 * (1 / ((j.factorial : ℝ) * Real.Gamma ((m + 1) + j + 1)) * y ^ (2 * j)) =
      (-m) * (1 / (((j + 1).factorial : ℝ) * Real.Gamma (m + (j + 1 : ℕ) + 1)) * y ^ (2 * (j + 1))) +
      (1 / (((j + 1).factorial : ℝ) * Real.Gamma (m + j + 1)) * y ^ (2 * (j + 1))) := by
    intro j
    have hg : (m + j + 1) / Real.Gamma ((m + j + 1) + 1) = 1 / Real.Gamma (m + j + 1) :=
      div_gamma_add_one (m + j + 1)
    have hg1 : (m + 1) + (j : ℝ) + 1 = (m + (j : ℝ) + 1) + 1 := by ring
    have hg2 : m + ((j + 1 : ℕ) : ℝ) + 1 = (m + (j : ℝ) + 1) + 1 := by push_cast; ring
    have hfac : (((j + 1).factorial : ℕ) : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_ne : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [hg1, hg2, hfac]
    have hpow_y : y ^ (2 * (j + 1)) = y ^ 2 * y ^ (2 * j) := by
      rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]
    rw [hpow_y]
    have hkey :
        1 / ((j.factorial : ℝ) * Real.Gamma (m + j + 1 + 1)) =
        (-m) / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1 + 1)) +
        1 / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1)) := by
      by_cases hgz : Real.Gamma (m + j + 1 + 1) = 0
      · have hgz0 : Real.Gamma (m + j + 1) = 0 := by
          rw [hgz, div_zero] at hg
          have h1 : (Real.Gamma (m + j + 1))⁻¹ = 0 := by simpa [one_div] using hg.symm
          exact inv_eq_zero.mp h1
        simp [hgz, hgz0]
      · have h1 :
            1 / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1)) =
            (m + j + 1) / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1 + 1)) := by
          calc
            1 / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1))
                = (1 / (((j : ℝ) + 1) * (j.factorial : ℝ))) * (1 / Real.Gamma (m + j + 1)) := by
              rw [one_div_mul_one_div]
            _ = (1 / (((j : ℝ) + 1) * (j.factorial : ℝ))) * ((m + j + 1) / Real.Gamma (m + j + 1 + 1)) := by
              rw [← hg]
            _ = (m + j + 1) / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1 + 1)) := by
              rw [div_mul_div_comm, one_mul]
        rw [h1]
        field_simp [hfac_ne, hj1_ne, hgz]
        ring
    calc
      y ^ 2 * (1 / ((j.factorial : ℝ) * Real.Gamma (m + j + 1 + 1)) * y ^ (2 * j))
          = y ^ 2 * y ^ (2 * j) * (1 / ((j.factorial : ℝ) * Real.Gamma (m + j + 1 + 1))) := by ring
      _ = y ^ 2 * y ^ (2 * j) *
            ((-m) / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1 + 1)) +
            1 / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1))) := by rw [hkey]
      _ = (-m) * (1 / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1 + 1)) * (y ^ 2 * y ^ (2 * j))) +
          1 / (((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (m + j + 1)) * (y ^ 2 * y ^ (2 * j)) := by ring
  have htsum_eq :
      y ^ 2 * (∑' j : ℕ, 1 / ((j.factorial : ℝ) * Real.Gamma ((m + 1) + j + 1)) * y ^ (2 * j)) =
      (-m) * (∑' j : ℕ, 1 / (((j + 1).factorial : ℝ) * Real.Gamma (m + (j + 1 : ℕ) + 1)) * y ^ (2 * (j + 1))) +
      (∑' j : ℕ, 1 / (((j + 1).factorial : ℝ) * Real.Gamma (m + j + 1)) * y ^ (2 * (j + 1))) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hsum_m_shift.mul_left (-m)).tsum_add hsum_m1_shift]
    exact tsum_congr hterm
  dsimp only [besselI]
  rw [hxy]
  change y ^ (m + 1) * _ = -(m / y) * (y ^ m * _) + y ^ (m - 1) * _
  rw [hm_split, hm1_split]
  have hp1 : y ^ (m + 1) = y ^ (m - 1) * y ^ 2 := by
    rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy]
    congr 1; push_cast; ring
  have hpm : -(m / y) * y ^ m = y ^ (m - 1) * (-m) := by
    have h1 : y ^ m = y ^ (m - 1) * y ^ (1 : ℝ) := by
      rw [← Real.rpow_add hy]; congr 1; ring
    rw [h1, Real.rpow_one]
    field_simp [hy.ne']
  have h0 : (-m) * (1 / Real.Gamma (m + 1)) + 1 / Real.Gamma m = 0 := by
    have h := div_gamma_add_one m
    linarith [show (-m) * (1 / Real.Gamma (m + 1)) = -(m / Real.Gamma (m + 1)) by ring]
  calc
    y ^ (m + 1) * ∑' k : ℕ, 1 / ((k.factorial : ℝ) * Real.Gamma (m + 1 + k + 1)) * y ^ (2 * k)
        = y ^ (m - 1) * (y ^ 2 * ∑' k : ℕ, 1 / ((k.factorial : ℝ) * Real.Gamma (m + 1 + k + 1)) * y ^ (2 * k)) := by
      rw [hp1, mul_assoc]
    _ = y ^ (m - 1) * ((-m) * (∑' j : ℕ, 1 / (((j + 1).factorial : ℝ) * Real.Gamma (m + (j + 1 : ℕ) + 1)) * y ^ (2 * (j + 1))) +
          (∑' j : ℕ, 1 / (((j + 1).factorial : ℝ) * Real.Gamma (m + j + 1)) * y ^ (2 * (j + 1)))) := by
      rw [htsum_eq]
    _ = y ^ (m - 1) * (-m) * (1 / Real.Gamma (m + 1) +
          ∑' j : ℕ, 1 / (((j + 1).factorial : ℝ) * Real.Gamma (m + (j + 1 : ℕ) + 1)) * y ^ (2 * (j + 1))) +
        y ^ (m - 1) * (1 / Real.Gamma m +
          ∑' j : ℕ, 1 / (((j + 1).factorial : ℝ) * Real.Gamma (m + j + 1)) * y ^ (2 * (j + 1))) := by
      have : y ^ (m - 1) * ((-m) * (1 / Real.Gamma (m + 1)) + 1 / Real.Gamma m) = 0 := by rw [h0, mul_zero]
      linarith
    _ = -(m / y) * (y ^ m * (1 / Real.Gamma (m + 1) +
          ∑' j : ℕ, 1 / (((j + 1).factorial : ℝ) * Real.Gamma (m + (j + 1 : ℕ) + 1)) * y ^ (2 * (j + 1)))) +
        y ^ (m - 1) * (1 / Real.Gamma m +
          ∑' j : ℕ, 1 / (((j + 1).factorial : ℝ) * Real.Gamma (m + j + 1)) * y ^ (2 * (j + 1))) := by
      rw [← mul_assoc, hpm]

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_07564.main := by
  intro m x hx
  have hJ := besselJ_rec m x hx
  have hI := besselI_rec m x hx
  refine ⟨hJ, hI, ?_, ?_⟩
  · intro hIm1
    have hJ1 := besselJ_rec (m - 1) x hx
    have hI1 := besselI_rec (m - 1) x hx
    have hm1 : (m - 1) + 1 = m := sub_add_cancel m 1
    rw [hm1] at hJ1 hI1
    dsimp only [W, F]
    rw [show (m + 1) - 1 = m by ring, hJ, hI]
    -- Eliminate besselJ (m - 2) and besselI (m - 2) using hJ1 and hI1:
    have hJm2 : besselJ ((m - 1) - 1) x = 2 * (m - 1) / x * besselJ (m - 1) x - besselJ m x := by
      linarith
    have hIm2 : besselI ((m - 1) - 1) x = besselI m x + 2 * (m - 1) / x * besselI (m - 1) x := by
      linarith
    rw [hJm2, hIm2]
    field_simp [hx.ne', hIm1]
    ring
  · intro hIp1
    have hJ1 := besselJ_rec (m - 1) x hx
    have hI1 := besselI_rec (m - 1) x hx
    have hm1 : (m - 1) + 1 = m := sub_add_cancel m 1
    rw [hm1] at hJ1 hI1
    dsimp only [W, G]
    rw [show (m + 1) - 1 = m by ring]
    field_simp [hx.ne', hIp1]
    have hJm2 : besselJ ((m - 1) - 1) x = 2 * (m - 1) / x * besselJ (m - 1) x - besselJ m x := by
      linarith
    have hIm2 : besselI ((m - 1) - 1) x = besselI m x + 2 * (m - 1) / x * besselI (m - 1) x := by
      linarith
    rw [hJm2, hIm2, hJ, hI]
    field_simp [hx.ne']
    ring
