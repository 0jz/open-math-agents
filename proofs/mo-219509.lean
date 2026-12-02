import OMAStatements.S_mo_219509
import Mathlib

namespace OMA.S_mo_219509

open Filter Topology

private noncomputable def rDen (j : ℕ) : ℝ :=
  1 + (1 / 4 : ℝ) ^ (4 * j + 2)

private noncomputable def rNum (j : ℕ) : ℝ :=
  let s : ℝ := (-1) ^ j
  s * (1 / 4 : ℝ) ^ (2 * j) * (1 - s * (1 / 4 : ℝ) ^ (2 * j - 1)) *
    (1 - s * (1 / 4 : ℝ) ^ (2 * j + 1))

private noncomputable def rTail : ℕ → ℕ → ℝ × ℝ
  | 0, j => (rDen j, 1)
  | n + 1, j =>
      let tail := rTail n (j + 1)
      (rDen j * tail.1 + rNum (j + 1) * tail.2, tail.1)

private noncomputable def rPoch (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 + (1 / 4 : ℝ) ^ (2 * i + 1)) / (1 - (1 / 4 : ℝ) ^ (2 * i + 2))

private lemma rNum_abs_le {j : ℕ} (hj : 2 ≤ j) : |rNum j| ≤ 1 / 100 := by
  unfold rNum
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have h1 : |(1 / 4 : ℝ) ^ (2 * j)| ≤ (1 / 4 : ℝ) ^ 4 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have h2 : |1 - (-1 : ℝ) ^ j * (1 / 4 : ℝ) ^ (2 * j - 1)| ≤ 5 / 4 := by
    have hp : (1 / 4 : ℝ) ^ (2 * j - 1) ≤ 1 / 4 := by
      have : (1 / 4 : ℝ) ^ (2 * j - 1) ≤ (1 / 4 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      simpa using this
    have hab : |(-1 : ℝ) ^ j * (1 / 4 : ℝ) ^ (2 * j - 1)| ≤ 1 / 4 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
      exact hp
    calc |1 - (-1 : ℝ) ^ j * (1 / 4 : ℝ) ^ (2 * j - 1)|
        ≤ |1| + |(-1 : ℝ) ^ j * (1 / 4 : ℝ) ^ (2 * j - 1)| := abs_sub _ _
      _ ≤ 1 + 1 / 4 := by norm_num; linarith
      _ = 5 / 4 := by norm_num
  have h3 : |1 - (-1 : ℝ) ^ j * (1 / 4 : ℝ) ^ (2 * j + 1)| ≤ 5 / 4 := by
    have hp : (1 / 4 : ℝ) ^ (2 * j + 1) ≤ 1 / 4 := by
      have : (1 / 4 : ℝ) ^ (2 * j + 1) ≤ (1 / 4 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      simpa using this
    have hab : |(-1 : ℝ) ^ j * (1 / 4 : ℝ) ^ (2 * j + 1)| ≤ 1 / 4 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
      exact hp
    calc |1 - (-1 : ℝ) ^ j * (1 / 4 : ℝ) ^ (2 * j + 1)|
        ≤ |1| + |(-1 : ℝ) ^ j * (1 / 4 : ℝ) ^ (2 * j + 1)| := abs_sub _ _
      _ ≤ 1 + 1 / 4 := by norm_num; linarith
      _ = 5 / 4 := by norm_num
  have hmul : (1 / 4 : ℝ) ^ (2 * j) * |1 - (-1 : ℝ) ^ j * (1 / 4 : ℝ) ^ (2 * j - 1)| *
      |1 - (-1 : ℝ) ^ j * (1 / 4 : ℝ) ^ (2 * j + 1)| ≤ (1 / 4 : ℝ) ^ 4 * (5 / 4) * (5 / 4) := by
    have ha : (1 / 4 : ℝ) ^ (2 * j) ≤ (1 / 4 : ℝ) ^ 4 := by
      rw [abs_of_nonneg (by positivity)] at h1; exact h1
    have h12 : (1 / 4 : ℝ) ^ (2 * j) * |1 - (-1 : ℝ) ^ j * (1 / 4 : ℝ) ^ (2 * j - 1)| ≤
        (1 / 4 : ℝ) ^ 4 * (5 / 4) :=
      mul_le_mul ha h2 (abs_nonneg _) (by positivity)
    exact mul_le_mul h12 h3 (abs_nonneg _) (by positivity)
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ))] at *
  have hnum : (1 / 4 : ℝ) ^ 4 * (5 / 4) * (5 / 4) ≤ 1 / 100 := by norm_num
  linarith

private lemma rTail_bounds : ∀ n j : ℕ, 1 ≤ j →
    0 < (rTail n j).1 ∧ 0 < (rTail n j).2 ∧ 4 * (rTail n j).2 ≤ 5 * (rTail n j).1 := by
  intro n
  induction n with
  | zero =>
    intro j _
    simp only [rTail, rDen]
    have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (4 * j + 2) := by positivity
    refine ⟨by linarith, by norm_num, by linarith⟩
  | succ n ih =>
    intro j hj
    have hih := ih (j + 1) (by omega)
    rcases hih with ⟨ht1, ht2, hrat⟩
    simp only [rTail]
    have hden : 1 ≤ rDen j := by
      unfold rDen
      have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (4 * j + 2) := by positivity
      linarith
    have hnum : -(1 / 100 : ℝ) ≤ rNum (j + 1) := by
      have := (abs_le.mp (rNum_abs_le (by omega : 2 ≤ j + 1))).1
      exact this
    have h1 : 4 * (rTail n (j + 1)).1 ≤ 5 * (rDen j * (rTail n (j + 1)).1 + rNum (j + 1) * (rTail n (j + 1)).2) := by
      have hterm1 : (rTail n (j + 1)).1 ≤ rDen j * (rTail n (j + 1)).1 := by nlinarith
      have hterm2 : -(1 / 100 : ℝ) * (rTail n (j + 1)).2 ≤ rNum (j + 1) * (rTail n (j + 1)).2 := by nlinarith
      nlinarith
    refine ⟨by linarith, ht1, h1⟩

private lemma rTail_zero_ratio (m : ℕ) :
    0 < (rTail (m + 1) 0).1 ∧
    (1 / 2 : ℝ) * (1 - 1 / 4) * (rTail (m + 1) 0).2 / (rTail (m + 1) 0).1 ≤ 15 / 38 := by
  have h1 := rTail_bounds m 1 le_rfl
  rcases h1 with ⟨ht1, ht2, hrat⟩
  simp only [rTail]
  have hd0 : rDen 0 = 17 / 16 := by unfold rDen; norm_num
  have hn1 : rNum 1 = -325 / 4096 := by unfold rNum; norm_num
  rw [hd0, hn1]
  have hden_lb : (19 / 20 : ℝ) * (rTail m 1).1 ≤
      17 / 16 * (rTail m 1).1 + -325 / 4096 * (rTail m 1).2 := by
    nlinarith
  have hpos : 0 < 17 / 16 * (rTail m 1).1 + -325 / 4096 * (rTail m 1).2 := by linarith
  refine ⟨hpos, ?_⟩
  rw [div_le_iff₀ hpos]
  linarith

private lemma rPoch_bounds (n : ℕ) : 1 ≤ rPoch n ∧ rPoch n ≤ (4 / 3 : ℝ) ^ n := by
  unfold rPoch
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ (4 / 3 : ℝ)]
    have hfac_lb : 1 ≤ (1 + (1 / 4 : ℝ) ^ (2 * n + 1)) / (1 - (1 / 4 : ℝ) ^ (2 * n + 2)) := by
      have hpow1 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (2 * n + 1) := by positivity
      have hpow2 : (1 / 4 : ℝ) ^ (2 * n + 2) ≤ 1 / 16 := by
        have : (1 / 4 : ℝ) ^ (2 * n + 2) ≤ (1 / 4 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        linarith [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]
      rw [one_le_div (by linarith)]
      have hpow2_nn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (2 * n + 2) := by positivity
      linarith
    have hfac_ub : (1 + (1 / 4 : ℝ) ^ (2 * n + 1)) / (1 - (1 / 4 : ℝ) ^ (2 * n + 2)) ≤ 4 / 3 := by
      have hpow1 : (1 / 4 : ℝ) ^ (2 * n + 1) ≤ 1 / 4 := by
        have : (1 / 4 : ℝ) ^ (2 * n + 1) ≤ (1 / 4 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        simpa using this
      have hpow2 : (1 / 4 : ℝ) ^ (2 * n + 2) ≤ 1 / 16 := by
        have : (1 / 4 : ℝ) ^ (2 * n + 2) ≤ (1 / 4 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        linarith [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]
      rw [div_le_iff₀ (by linarith)]
      linarith
    exact ⟨by nlinarith, mul_le_mul ih.2 hfac_ub (by linarith) (by positivity)⟩

private theorem w_disproof :
    ¬ (type_of% @OMA.S_mo_219509.main) := by
  intro h
  have hq0 : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have hqnorm : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hw2 : (1 / 2 : ℂ) ^ 2 = (1 / 4 : ℂ) := by norm_num
  have hmain := h (1 / 4 : ℂ) (1 / 2 : ℂ) hq0 hqnorm hw2
  have ⟨tf, htend, htf0, htfS⟩ :
      ∃ tf : ℕ → ℕ → ℂ × ℂ,
        Tendsto (fun n : ℕ => (1 / 2 : ℂ) * (1 - (1 / 4 : ℂ)) * (tf n 0).2 / (tf n 0).1)
          atTop
          (𝓝 ((1 / 2 : ℂ) *
            ((∑' n : ℕ, (1 / 4 : ℂ) ^ (n * (n + 1)) *
                ∏ i ∈ Finset.range n, (1 + (1 / 4 : ℂ) ^ (2 * i + 1)) / (1 - (1 / 4 : ℂ) ^ (2 * i + 2))) /
             (∑' n : ℕ, (1 / 4 : ℂ) ^ (n ^ 2) *
                ∏ i ∈ Finset.range n, (1 + (1 / 4 : ℂ) ^ (2 * i + 1)) / (1 - (1 / 4 : ℂ) ^ (2 * i + 2)))))) ∧
        (∀ j, tf 0 j = ((rDen j : ℂ), 1)) ∧
        (∀ n j, tf (n + 1) j =
          ((rDen j : ℂ) * (tf n (j + 1)).1 + (rNum (j + 1) : ℂ) * (tf n (j + 1)).2,
            (tf n (j + 1)).1)) :=
    ⟨_, hmain.2,
      fun j => by simp only [rDen]; push_cast; rfl,
      fun n j => by simp only [rDen, rNum]; push_cast; rfl⟩
  have htf_eq : ∀ n j, tf n j = (((rTail n j).1 : ℂ), ((rTail n j).2 : ℂ)) := by
    intro n
    induction n with
    | zero =>
      intro j
      rw [htf0 j]
      rfl
    | succ n ih =>
      intro j
      rw [htfS n j, ih (j + 1)]
      simp only [rTail]
      push_cast
      rfl
  have hre_tend : Tendsto
      (fun n : ℕ => ((1 / 2 : ℂ) * (1 - (1 / 4 : ℂ)) * (tf n 0).2 / (tf n 0).1).re)
      atTop
      (𝓝 (((1 / 2 : ℂ) *
        ((∑' n : ℕ, (1 / 4 : ℂ) ^ (n * (n + 1)) *
            ∏ i ∈ Finset.range n, (1 + (1 / 4 : ℂ) ^ (2 * i + 1)) / (1 - (1 / 4 : ℂ) ^ (2 * i + 2))) /
         (∑' n : ℕ, (1 / 4 : ℂ) ^ (n ^ 2) *
            ∏ i ∈ Finset.range n, (1 + (1 / 4 : ℂ) ^ (2 * i + 1)) / (1 - (1 / 4 : ℂ) ^ (2 * i + 2))))).re)) :=
    (Complex.continuous_re.tendsto _).comp htend
  have hnum_sum : Summable fun n : ℕ => (1 / 4 : ℝ) ^ (n * (n + 1)) * rPoch n := by
    refine Summable.of_nonneg_of_le (fun n => by have := (rPoch_bounds n).1; positivity)
      (fun n => ?_) (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) < 1))
    have hp := (rPoch_bounds n).2
    have hpow : (1 / 4 : ℝ) ^ (n * (n + 1)) ≤ (1 / 4 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_mul_of_pos_right n (Nat.succ_pos n))
    calc (1 / 4 : ℝ) ^ (n * (n + 1)) * rPoch n
        ≤ (1 / 4 : ℝ) ^ n * (4 / 3 : ℝ) ^ n := mul_le_mul hpow hp (by have := (rPoch_bounds n).1; linarith) (by positivity)
      _ = (1 / 3 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have hden_sum : Summable fun n : ℕ => (1 / 4 : ℝ) ^ (n ^ 2) * rPoch n := by
    refine Summable.of_nonneg_of_le (fun n => by have := (rPoch_bounds n).1; positivity)
      (fun n => ?_) (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) < 1))
    have hp := (rPoch_bounds n).2
    have hpow : (1 / 4 : ℝ) ^ (n ^ 2) ≤ (1 / 4 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by nlinarith)
    calc (1 / 4 : ℝ) ^ (n ^ 2) * rPoch n
        ≤ (1 / 4 : ℝ) ^ n * (4 / 3 : ℝ) ^ n := mul_le_mul hpow hp (by have := (rPoch_bounds n).1; linarith) (by positivity)
      _ = (1 / 3 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  set numR : ℝ := ∑' n : ℕ, (1 / 4 : ℝ) ^ (n * (n + 1)) * rPoch n
  set denR : ℝ := ∑' n : ℕ, (1 / 4 : ℝ) ^ (n ^ 2) * rPoch n
  have hlim_re : (((1 / 2 : ℂ) *
      ((∑' n : ℕ, (1 / 4 : ℂ) ^ (n * (n + 1)) *
          ∏ i ∈ Finset.range n, (1 + (1 / 4 : ℂ) ^ (2 * i + 1)) / (1 - (1 / 4 : ℂ) ^ (2 * i + 2))) /
       (∑' n : ℕ, (1 / 4 : ℂ) ^ (n ^ 2) *
          ∏ i ∈ Finset.range n, (1 + (1 / 4 : ℂ) ^ (2 * i + 1)) / (1 - (1 / 4 : ℂ) ^ (2 * i + 2))))).re) =
      (1 / 2 : ℝ) * (numR / denR) := by
    have h1 : (∑' n : ℕ, (1 / 4 : ℂ) ^ (n * (n + 1)) *
        ∏ i ∈ Finset.range n, (1 + (1 / 4 : ℂ) ^ (2 * i + 1)) / (1 - (1 / 4 : ℂ) ^ (2 * i + 2))) = (numR : ℂ) := by
      have hcast : ∀ n : ℕ, (1 / 4 : ℂ) ^ (n * (n + 1)) *
          (∏ i ∈ Finset.range n, (1 + (1 / 4 : ℂ) ^ (2 * i + 1)) / (1 - (1 / 4 : ℂ) ^ (2 * i + 2))) =
          (((1 / 4 : ℝ) ^ (n * (n + 1)) * rPoch n : ℝ) : ℂ) := by
        intro n; simp only [rPoch]; push_cast; rfl
      simp_rw [hcast]
      exact (Complex.ofReal_tsum _).symm
    have h2 : (∑' n : ℕ, (1 / 4 : ℂ) ^ (n ^ 2) *
        ∏ i ∈ Finset.range n, (1 + (1 / 4 : ℂ) ^ (2 * i + 1)) / (1 - (1 / 4 : ℂ) ^ (2 * i + 2))) = (denR : ℂ) := by
      have hcast : ∀ n : ℕ, (1 / 4 : ℂ) ^ (n ^ 2) *
          (∏ i ∈ Finset.range n, (1 + (1 / 4 : ℂ) ^ (2 * i + 1)) / (1 - (1 / 4 : ℂ) ^ (2 * i + 2))) =
          (((1 / 4 : ℝ) ^ (n ^ 2) * rPoch n : ℝ) : ℂ) := by
        intro n; simp only [rPoch]; push_cast; rfl
      simp_rw [hcast]
      exact (Complex.ofReal_tsum _).symm
    rw [h1, h2]
    have h3 : (1 / 2 : ℂ) * ((numR : ℂ) / (denR : ℂ)) = (((1 / 2 : ℝ) * (numR / denR) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h3, Complex.ofReal_re]
  have hle_lim : (1 / 2 : ℝ) * (numR / denR) ≤ 15 / 38 := by
    rw [← hlim_re]
    refine le_of_tendsto hre_tend ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [htf_eq (m + 1) 0]
    have hre : (((1 / 2 : ℂ) * (1 - (1 / 4 : ℂ)) * ((rTail (m + 1) 0).2 : ℂ) /
        ((rTail (m + 1) 0).1 : ℂ)).re) =
        (1 / 2 : ℝ) * (1 - 1 / 4) * (rTail (m + 1) 0).2 / (rTail (m + 1) 0).1 := by
      have hcast : (1 / 2 : ℂ) * (1 - (1 / 4 : ℂ)) * ((rTail (m + 1) 0).2 : ℂ) /
          ((rTail (m + 1) 0).1 : ℂ) =
          (((1 / 2 : ℝ) * (1 - 1 / 4) * (rTail (m + 1) 0).2 / (rTail (m + 1) 0).1 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [hre]
    exact (rTail_zero_ratio m).2
  have hnum_lb : (13 / 12 : ℝ) ≤ numR := by
    have h2 : ∑ n ∈ Finset.range 2, (1 / 4 : ℝ) ^ (n * (n + 1)) * rPoch n ≤ numR :=
      hnum_sum.sum_le_tsum (Finset.range 2) (fun n _ => by have := (rPoch_bounds n).1; positivity)
    have hcalc : ∑ n ∈ Finset.range 2, (1 / 4 : ℝ) ^ (n * (n + 1)) * rPoch n = 13 / 12 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [rPoch, Finset.range_zero, Finset.prod_empty, Finset.range_one, Finset.prod_singleton]
      norm_num
    linarith
  have hden_pos : 0 < denR := by
    have h1 : (1 : ℝ) ≤ denR := by
      have h0 : ∑ n ∈ Finset.range 1, (1 / 4 : ℝ) ^ (n ^ 2) * rPoch n ≤ denR :=
        hden_sum.sum_le_tsum (Finset.range 1) (fun n _ => by have := (rPoch_bounds n).1; positivity)
      simp only [Finset.sum_range_one, rPoch, Finset.range_zero, Finset.prod_empty] at h0
      linarith
    linarith
  have hden_ub : denR ≤ 227 / 168 := by
    have hsplit := hden_sum.sum_add_tsum_nat_add 2
    have hfirst2 : ∑ n ∈ Finset.range 2, (1 / 4 : ℝ) ^ (n ^ 2) * rPoch n = 4 / 3 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [rPoch, Finset.range_zero, Finset.prod_empty, Finset.range_one, Finset.prod_singleton]
      norm_num
    have htail_le : ∑' n : ℕ, (1 / 4 : ℝ) ^ ((n + 2) ^ 2) * rPoch (n + 2) ≤ 1 / 56 := by
      have hgeom : Summable fun n : ℕ => (1 / 64 : ℝ) * (1 / 8 : ℝ) ^ n :=
        (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
      have hle : ∑' n : ℕ, (1 / 4 : ℝ) ^ ((n + 2) ^ 2) * rPoch (n + 2) ≤
          ∑' n : ℕ, (1 / 64 : ℝ) * (1 / 8 : ℝ) ^ n := by
        refine (hden_sum.comp_injective (add_left_injective 2)).tsum_le_tsum (fun n => ?_) hgeom
        have hp : rPoch (n + 2) ≤ (2 : ℝ) ^ (n + 2) :=
          (rPoch_bounds (n + 2)).2.trans (pow_le_pow_left₀ (by positivity) (by norm_num) _)
        have hpow : (1 / 4 : ℝ) ^ ((n + 2) ^ 2) ≤ (1 / 4 : ℝ) ^ (2 * (n + 2)) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by nlinarith)
        calc (1 / 4 : ℝ) ^ ((n + 2) ^ 2) * rPoch (n + 2)
            ≤ (1 / 4 : ℝ) ^ (2 * (n + 2)) * (2 : ℝ) ^ (n + 2) :=
              mul_le_mul hpow hp (by have := (rPoch_bounds (n + 2)).1; linarith) (by positivity)
          _ = ((1 / 4 : ℝ) ^ 2 * 2) ^ (n + 2) := by rw [pow_mul, ← mul_pow]
          _ = (1 / 8 : ℝ) ^ (n + 2) := by norm_num
          _ = (1 / 64 : ℝ) * (1 / 8 : ℝ) ^ n := by rw [pow_add]; norm_num; ring
      have hgeom_val : ∑' n : ℕ, (1 / 64 : ℝ) * (1 / 8 : ℝ) ^ n = 1 / 56 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
        norm_num
      linarith
    linarith
  have hcontr : (15 / 38 : ℝ) < (1 / 2 : ℝ) * (numR / denR) := by
    rw [mul_div_assoc', lt_div_iff₀ hden_pos]
    linarith
  linarith

end OMA.S_mo_219509

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219509.main) := OMA.S_mo_219509.w_disproof
