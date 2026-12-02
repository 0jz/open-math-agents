import OMAStatements.S_mo_267841
import Mathlib

namespace OMA.S_mo_267841

open Filter Topology

private lemma qPoch_succ (a q : ℂ) (n : ℕ) :
    qPoch a q (n + 1) = qPoch a q n * (1 - a * q ^ n) := by
  simp [qPoch, Finset.prod_range_succ]

private lemma norm_qPoch_le (a q : ℂ) (hq1 : ‖q‖ < 1) (n : ℕ) :
    ‖qPoch a q n‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq1
  have hprod : ‖qPoch a q n‖ ≤ ∏ i ∈ Finset.range n, Real.exp (‖a‖ * ‖q‖ ^ i) := by
    rw [qPoch, norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
    calc ‖1 - a * q ^ i‖ ≤ ‖(1 : ℂ)‖ + ‖a * q ^ i‖ := norm_sub_le _ _
      _ = 1 + ‖a‖ * ‖q‖ ^ i := by simp [norm_pow]
      _ ≤ Real.exp (‖a‖ * ‖q‖ ^ i) := by linarith [Real.add_one_le_exp (‖a‖ * ‖q‖ ^ i)]
  rw [← Real.exp_sum] at hprod
  refine le_trans hprod (Real.exp_le_exp.mpr ?_)
  rw [← Finset.mul_sum]
  have hgeom : (∑ i ∈ Finset.range n, ‖q‖ ^ i) ≤ (1 - ‖q‖)⁻¹ := by
    rw [geom_sum_eq (ne_of_lt hq1), ← neg_div_neg_eq, neg_sub, neg_sub]
    have hnn : 0 ≤ ‖q‖ ^ n := pow_nonneg (norm_nonneg _) _
    rw [div_eq_mul_inv]
    calc (1 - ‖q‖ ^ n) * (1 - ‖q‖)⁻¹ ≤ 1 * (1 - ‖q‖)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (le_of_lt h1q))
      _ = (1 - ‖q‖)⁻¹ := one_mul _
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hgeom (norm_nonneg a)

private lemma exists_norm_qPoch_ge (c q : ℂ) (hq1 : ‖q‖ < 1) (hc : ∀ n : ℕ, c * q ^ n ≠ 1) :
    ∃ m : ℝ, 0 < m ∧ ∀ n : ℕ, m ≤ ‖qPoch c q n‖ := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq1
  have htend : Tendsto (fun i : ℕ => ‖c‖ * ‖q‖ ^ i) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).const_mul ‖c‖
    simpa using this
  have hev : ∀ᶠ i in atTop, ‖c‖ * ‖q‖ ^ i ≤ 1 / 2 :=
    htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let m0 : ℝ := ∏ i ∈ Finset.range N, min 1 ‖1 - c * q ^ i‖
  have hm0_pos : 0 < m0 := by
    refine Finset.prod_pos fun i _ => lt_min zero_lt_one ?_
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hc i).symm)
  have hm0_le : ∀ k ≤ N, m0 ≤ ‖qPoch c q k‖ := fun k hk => by
    rw [qPoch, norm_prod]
    have hsub : Finset.range k ⊆ Finset.range N := Finset.range_mono hk
    have h1 : m0 ≤ ∏ i ∈ Finset.range k, min 1 ‖1 - c * q ^ i‖ := by
      dsimp only [m0]
      rw [← Finset.prod_sdiff hsub]
      have hsdiff_le : (∏ i ∈ Finset.range N \ Finset.range k, min 1 ‖1 - c * q ^ i‖) ≤ 1 :=
        Finset.prod_le_one (fun i _ => le_min zero_le_one (norm_nonneg _))
          (fun i _ => min_le_left _ _)
      have hpos_k : 0 ≤ ∏ i ∈ Finset.range k, min 1 ‖1 - c * q ^ i‖ :=
        Finset.prod_nonneg fun i _ => le_min zero_le_one (norm_nonneg _)
      calc (∏ i ∈ Finset.range N \ Finset.range k, min 1 ‖1 - c * q ^ i‖) *
            (∏ i ∈ Finset.range k, min 1 ‖1 - c * q ^ i‖)
          ≤ 1 * (∏ i ∈ Finset.range k, min 1 ‖1 - c * q ^ i‖) :=
            mul_le_mul_of_nonneg_right hsdiff_le hpos_k
        _ = ∏ i ∈ Finset.range k, min 1 ‖1 - c * q ^ i‖ := one_mul _
    refine le_trans h1 (Finset.prod_le_prod (fun i _ => le_min zero_le_one (norm_nonneg _))
      fun i _ => min_le_right _ _)
  let Mtail : ℝ := Real.exp (-(2 * ‖c‖ / (1 - ‖q‖)))
  refine ⟨m0 * Mtail, mul_pos hm0_pos (Real.exp_pos _), fun n => ?_⟩
  by_cases hn : n ≤ N
  · have hMtail_le : Mtail ≤ 1 := by
      dsimp only [Mtail]
      rw [Real.exp_le_one_iff]
      have : 0 ≤ 2 * ‖c‖ / (1 - ‖q‖) := by positivity
      linarith
    calc m0 * Mtail ≤ m0 * 1 := mul_le_mul_of_nonneg_left hMtail_le (le_of_lt hm0_pos)
      _ = m0 := mul_one _
      _ ≤ ‖qPoch c q n‖ := hm0_le n hn
  · have hNn : N ≤ n := le_of_not_ge hn
    have hsplit : ‖qPoch c q n‖ = ‖qPoch c q N‖ *
        ∏ i ∈ Finset.Ico N n, ‖1 - c * q ^ i‖ := by
      rw [qPoch, qPoch, norm_prod, norm_prod, ← Finset.prod_union]
      · congr 1
        ext i
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2
        omega
    rw [hsplit]
    have htail : Mtail ≤ ∏ i ∈ Finset.Ico N n, ‖1 - c * q ^ i‖ := by
      have hfactor : ∀ i ∈ Finset.Ico N n,
          Real.exp (-(2 * (‖c‖ * ‖q‖ ^ i))) ≤ ‖1 - c * q ^ i‖ := fun i hi => by
        have hiN : N ≤ i := (Finset.mem_Ico.mp hi).1
        have hle : ‖c‖ * ‖q‖ ^ i ≤ 1 / 2 := hN i hiN
        set t : ℝ := ‖c‖ * ‖q‖ ^ i
        have ht0 : 0 ≤ t := by positivity
        have hnorm : 1 - t ≤ ‖1 - c * q ^ i‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) (c * q ^ i)
          simpa [t, norm_mul, norm_pow] using htri
        have hexp_ge : 1 ≤ (1 - t) * Real.exp (2 * t) := by
          have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
          have h2 : (1 - t) * (1 + 2 * t) ≤ (1 - t) * Real.exp (2 * t) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
          nlinarith
        have hinv : Real.exp (-(2 * t)) ≤ 1 - t := by
          rw [Real.exp_neg]
          have := mul_le_mul_of_nonneg_right hexp_ge (inv_nonneg.mpr (le_of_lt (Real.exp_pos (2 * t))))
          rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt (Real.exp_pos (2 * t))), mul_one, one_mul] at this
          exact this
        exact le_trans hinv hnorm
      have hprod : ∏ i ∈ Finset.Ico N n, Real.exp (-(2 * (‖c‖ * ‖q‖ ^ i))) ≤
          ∏ i ∈ Finset.Ico N n, ‖1 - c * q ^ i‖ :=
        Finset.prod_le_prod (fun _ _ => le_of_lt (Real.exp_pos _)) hfactor
      rw [← Real.exp_sum] at hprod
      refine le_trans ?_ hprod
      rw [Real.exp_le_exp]
      have hsum_le : ∑ i ∈ Finset.Ico N n, 2 * (‖c‖ * ‖q‖ ^ i) ≤ 2 * ‖c‖ / (1 - ‖q‖) := by
        have hsub : Finset.Ico N n ⊆ Finset.range n := fun i hi =>
          Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
        have h1 : ∑ i ∈ Finset.Ico N n, 2 * (‖c‖ * ‖q‖ ^ i) ≤
            ∑ i ∈ Finset.range n, 2 * (‖c‖ * ‖q‖ ^ i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        have h2 : ∑ i ∈ Finset.range n, 2 * (‖c‖ * ‖q‖ ^ i) =
            2 * ‖c‖ * ∑ i ∈ Finset.range n, ‖q‖ ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
        have hgeom : (∑ i ∈ Finset.range n, ‖q‖ ^ i) ≤ (1 - ‖q‖)⁻¹ := by
          rw [geom_sum_eq (ne_of_lt hq1), ← neg_div_neg_eq, neg_sub, neg_sub]
          have hnn : 0 ≤ ‖q‖ ^ n := pow_nonneg (norm_nonneg _) _
          rw [div_eq_mul_inv]
          calc (1 - ‖q‖ ^ n) * (1 - ‖q‖)⁻¹ ≤ 1 * (1 - ‖q‖)⁻¹ :=
                mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (le_of_lt h1q))
            _ = (1 - ‖q‖)⁻¹ := one_mul _
        rw [div_eq_mul_inv]
        calc ∑ i ∈ Finset.Ico N n, 2 * (‖c‖ * ‖q‖ ^ i)
            ≤ 2 * ‖c‖ * ∑ i ∈ Finset.range n, ‖q‖ ^ i := by linarith
          _ ≤ 2 * ‖c‖ * (1 - ‖q‖)⁻¹ := mul_le_mul_of_nonneg_left hgeom (by positivity)
      rw [Finset.sum_neg_distrib]
      linarith
    exact mul_le_mul (hm0_le N le_rfl) htail (le_of_lt (Real.exp_pos _)) (norm_nonneg _)

theorem solution_aux : type_of% @OMA.S_mo_267841.main := by
  intro a b c q hq0 hq1 hc
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hqq : ∀ n : ℕ, q * q ^ n ≠ 1 := fun n h => by
    have h1 : ‖q * q ^ n‖ = 1 := by rw [h, norm_one]
    rw [norm_mul, norm_pow, ← pow_succ'] at h1
    have hlt : ‖q‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero n)
    linarith
  let u : ℕ → ℂ := fun n => qPoch a q n * qPoch b q n / (qPoch c q n * qPoch q q n)
  have hu_bound : ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, ‖u n‖ ≤ M := by
    obtain ⟨mc, hmc_pos, hmc⟩ := exists_norm_qPoch_ge c q hq1 hc
    obtain ⟨mq, hmq_pos, hmq⟩ := exists_norm_qPoch_ge q q hq1 hqq
    let M : ℝ := Real.exp (‖a‖ / (1 - ‖q‖)) * Real.exp (‖b‖ / (1 - ‖q‖)) / (mc * mq)
    refine ⟨M, by positivity, fun n => ?_⟩
    dsimp only [u, M]
    rw [norm_div, norm_mul, norm_mul]
    have hnum : ‖qPoch a q n‖ * ‖qPoch b q n‖ ≤
        Real.exp (‖a‖ / (1 - ‖q‖)) * Real.exp (‖b‖ / (1 - ‖q‖)) :=
      mul_le_mul (norm_qPoch_le a q hq1 n) (norm_qPoch_le b q hq1 n)
        (norm_nonneg _) (le_of_lt (Real.exp_pos _))
    have hden : mc * mq ≤ ‖qPoch c q n‖ * ‖qPoch q q n‖ :=
      mul_le_mul (hmc n) (hmq n) (le_of_lt hmq_pos) (norm_nonneg _)
    exact div_le_div₀ (by positivity) hnum (mul_pos hmc_pos hmq_pos) hden
  obtain ⟨M, hM_pos, hM⟩ := hu_bound
  have hsumm : ∀ z : ℂ, ‖z‖ < 1 → Summable (fun n : ℕ => u n * z ^ n) := fun z hz => by
    refine Summable.of_norm_bounded (g := fun n : ℕ => M * ‖z‖ ^ n)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left M) fun n => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hM n) (pow_nonneg (norm_nonneg z) n)
  have hphi_an : AnalyticOnNhd ℂ (phi21 a b c q) (Metric.eball (0 : ℂ) 1) := by
    let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ u
    have hrad : (1 : ENNReal) ≤ p.radius := by
      refine p.le_radius_of_bound M fun n => ?_
      simp [p, hM n]
    have hfps : HasFPowerSeriesOnBall (fun z => ∑' n, u n * z ^ n) p 0 1 := by
      refine ⟨hrad, zero_lt_one, fun {y} hy => ?_⟩
      have hhy : ‖y‖ < 1 := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one,
          ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hy
        exact hy
      have hsum := (hsumm y hhy).hasSum
      simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hsum
    have hfeq : (fun z => ∑' n, u n * z ^ n) = phi21 a b c q := rfl
    rw [hfeq] at hfps
    exact hfps.analyticOnNhd
  have hrec : ∀ z : ℂ, ‖z‖ < 1 →
      phi21 a b c q z =
        ((q + c - (a + b) * q * z) * phi21 a b c q (q * z) +
          (a * b * q * z - c) * phi21 a b c q (q ^ 2 * z)) / (q * (1 - z)) := by
    intro z hz
    have hqz : ‖q * z‖ < 1 := by
      rw [norm_mul]
      calc ‖q‖ * ‖z‖ < 1 * 1 := mul_lt_mul'' hq1 hz (norm_nonneg q) (norm_nonneg z)
        _ = 1 := one_mul 1
    have hq2z : ‖q ^ 2 * z‖ < 1 := by
      rw [norm_mul, norm_pow]
      have hq2 : ‖q‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
      calc ‖q‖ ^ 2 * ‖z‖ < 1 * 1 := mul_lt_mul'' hq2 hz (pow_nonneg (norm_nonneg q) 2) (norm_nonneg z)
        _ = 1 := one_mul 1
    have hsz := hsumm z hz
    have hsqz := hsumm (q * z) hqz
    have hsq2z := hsumm (q ^ 2 * z) hq2z
    have hu_rec : ∀ n : ℕ,
        (1 - c * q ^ n) * (1 - q ^ (n + 1)) * u (n + 1) =
        (1 - a * q ^ n) * (1 - b * q ^ n) * u n := fun n => by
      dsimp only [u]
      rw [qPoch_succ a q n, qPoch_succ b q n, qPoch_succ c q n, qPoch_succ q q n]
      have hc0 : qPoch c q n ≠ 0 := by
        rw [qPoch, Finset.prod_ne_zero_iff]
        exact fun i _ => sub_ne_zero.mpr (hc i).symm
      have hq0' : qPoch q q n ≠ 0 := by
        rw [qPoch, Finset.prod_ne_zero_iff]
        exact fun i _ => sub_ne_zero.mpr (hqq i).symm
      have hc1 : 1 - c * q ^ n ≠ 0 := sub_ne_zero.mpr (hc n).symm
      have hq1' : 1 - q * q ^ n ≠ 0 := sub_ne_zero.mpr (hqq n).symm
      have hq1'' : 1 - q ^ n * q ≠ 0 := by rwa [mul_comm]
      have hpow : q ^ (n + 1) = q * q ^ n := pow_succ' q n
      rw [hpow]
      field_simp [hc0, hq0', hc1, hq1', hq1'']
    have hterm : ∀ n : ℕ,
        q * (u (n + 1) * z ^ (n + 1)) - (q + c) * (u (n + 1) * (q * z) ^ (n + 1)) +
          c * (u (n + 1) * (q ^ 2 * z) ^ (n + 1)) =
        q * z * (u n * z ^ n) - (a + b) * q * z * (u n * (q * z) ^ n) +
          a * b * q * z * (u n * (q ^ 2 * z) ^ n) := fun n => by
      have h1 := congrArg (· * (q * z ^ (n + 1))) (hu_rec n)
      calc q * (u (n + 1) * z ^ (n + 1)) - (q + c) * (u (n + 1) * (q * z) ^ (n + 1)) +
            c * (u (n + 1) * (q ^ 2 * z) ^ (n + 1))
          = (1 - c * q ^ n) * (1 - q ^ (n + 1)) * u (n + 1) * (q * z ^ (n + 1)) := by
            rw [mul_pow, mul_pow, pow_succ q n]; ring
        _ = (1 - a * q ^ n) * (1 - b * q ^ n) * u n * (q * z ^ (n + 1)) := h1
        _ = q * z * (u n * z ^ n) - (a + b) * q * z * (u n * (q * z) ^ n) +
            a * b * q * z * (u n * (q ^ 2 * z) ^ n) := by
            rw [mul_pow, mul_pow, pow_succ z n]; ring
    have hs_shift : ∀ w : ℂ, Summable (fun n => u n * w ^ n) →
        (∑' n : ℕ, u (n + 1) * w ^ (n + 1)) = (∑' n : ℕ, u n * w ^ n) - 1 := fun w hw => by
      have h0 : u 0 * w ^ 0 = 1 := by simp [u, qPoch]
      have hts := hw.tsum_eq_zero_add
      rw [h0] at hts
      linear_combination -hts
    have hs1 : Summable (fun n => u (n + 1) * z ^ (n + 1)) :=
      (summable_nat_add_iff (f := fun n => u n * z ^ n) 1).mpr hsz
    have hs2 : Summable (fun n => u (n + 1) * (q * z) ^ (n + 1)) :=
      (summable_nat_add_iff (f := fun n => u n * (q * z) ^ n) 1).mpr hsqz
    have hs3 : Summable (fun n => u (n + 1) * (q ^ 2 * z) ^ (n + 1)) :=
      (summable_nat_add_iff (f := fun n => u n * (q ^ 2 * z) ^ n) 1).mpr hsq2z
    have hsum_eq :
        (∑' n : ℕ, (q * (u (n + 1) * z ^ (n + 1)) - (q + c) * (u (n + 1) * (q * z) ^ (n + 1)) +
          c * (u (n + 1) * (q ^ 2 * z) ^ (n + 1)))) =
        ∑' n : ℕ, (q * z * (u n * z ^ n) - (a + b) * q * z * (u n * (q * z) ^ n) +
          a * b * q * z * (u n * (q ^ 2 * z) ^ n)) := tsum_congr hterm
    rw [((hs1.mul_left q).sub (hs2.mul_left (q + c))).tsum_add (hs3.mul_left c),
      (hs1.mul_left q).tsum_sub (hs2.mul_left (q + c)),
      tsum_mul_left, tsum_mul_left, tsum_mul_left,
      hs_shift z hsz, hs_shift (q * z) hsqz, hs_shift (q ^ 2 * z) hsq2z,
      ((hsz.mul_left (q * z)).sub (hsqz.mul_left ((a + b) * q * z))).tsum_add
        (hsq2z.mul_left (a * b * q * z)),
      (hsz.mul_left (q * z)).tsum_sub (hsqz.mul_left ((a + b) * q * z)),
      tsum_mul_left, tsum_mul_left, tsum_mul_left] at hsum_eq
    have h1z : 1 - z ≠ 0 := by
      intro h0
      have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
      rw [hz1, norm_one] at hz
      exact lt_irrefl 1 hz
    have hden : q * (1 - z) ≠ 0 := mul_ne_zero hqne h1z
    have hphi_def : ∀ w : ℂ, (∑' n : ℕ, u n * w ^ n) = phi21 a b c q w := fun _ => rfl
    rw [hphi_def z, hphi_def (q * z), hphi_def (q ^ 2 * z)] at hsum_eq
    rw [eq_div_iff hden]
    linear_combination hsum_eq
  let step : (ℂ → ℂ) → (ℂ → ℂ) := fun h z =>
    ((q + c - (a + b) * q * z) * h (q * z) + (a * b * q * z - c) * h (q ^ 2 * z)) / (q * (1 - z))
  let G : ℕ → ℂ → ℂ := fun N => Nat.rec (phi21 a b c q) (fun _ ih => step ih) N
  have hG_mero : ∀ N : ℕ, ∀ z : ℂ, ‖z‖ < ‖q‖⁻¹ ^ N → MeromorphicAt (G N) z := by
    intro N
    induction N with
    | zero =>
      intro z hz
      rw [pow_zero] at hz
      have hzeb : z ∈ Metric.eball (0 : ℂ) 1 := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one,
          ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
        exact hz
      exact (hphi_an z hzeb).meromorphicAt
    | succ N ih =>
      intro z hz
      have hqz : ‖q * z‖ < ‖q‖⁻¹ ^ N := by
        rw [norm_mul]
        have h1 : ‖q‖ * ‖z‖ < ‖q‖ * ‖q‖⁻¹ ^ (N + 1) := mul_lt_mul_of_pos_left hz hq0
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hq0), one_mul] at h1
        exact h1
      have hq2z : ‖q ^ 2 * z‖ < ‖q‖⁻¹ ^ N := by
        rw [norm_mul, norm_pow, sq, mul_assoc]
        calc ‖q‖ * (‖q‖ * ‖z‖) ≤ 1 * (‖q‖ * ‖z‖) :=
              mul_le_mul_of_nonneg_right (le_of_lt hq1) (by positivity)
          _ = ‖q‖ * ‖z‖ := one_mul _
          _ < ‖q‖⁻¹ ^ N := by simpa [norm_mul] using hqz
      have hm1 : MeromorphicAt (fun w => G N (q * w)) z :=
        (ih (q * z) hqz).comp_analyticAt (g := fun w => q * w) (by fun_prop)
      have hm2 : MeromorphicAt (fun w => G N (q ^ 2 * w)) z :=
        (ih (q ^ 2 * z) hq2z).comp_analyticAt (g := fun w => q ^ 2 * w) (by fun_prop)
      change MeromorphicAt (step (G N)) z
      dsimp only [step]
      fun_prop
  have hG_step : ∀ N : ℕ, ∀ z : ℂ, ‖z‖ < ‖q‖⁻¹ ^ N → G (N + 1) z = G N z := by
    intro N
    induction N with
    | zero =>
      intro z hz
      rw [pow_zero] at hz
      exact (hrec z hz).symm
    | succ N ih =>
      intro z hz
      have hqz : ‖q * z‖ < ‖q‖⁻¹ ^ N := by
        rw [norm_mul]
        have h1 : ‖q‖ * ‖z‖ < ‖q‖ * ‖q‖⁻¹ ^ (N + 1) := mul_lt_mul_of_pos_left hz hq0
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hq0), one_mul] at h1
        exact h1
      have hq2z : ‖q ^ 2 * z‖ < ‖q‖⁻¹ ^ N := by
        rw [norm_mul, norm_pow, sq, mul_assoc]
        calc ‖q‖ * (‖q‖ * ‖z‖) ≤ 1 * (‖q‖ * ‖z‖) :=
              mul_le_mul_of_nonneg_right (le_of_lt hq1) (by positivity)
          _ = ‖q‖ * ‖z‖ := one_mul _
          _ < ‖q‖⁻¹ ^ N := by simpa [norm_mul] using hqz
      change step (G (N + 1)) z = step (G N) z
      dsimp only [step]
      rw [ih (q * z) hqz, ih (q ^ 2 * z) hq2z]
  have hG_mono : ∀ {N M : ℕ}, N ≤ M → ∀ z : ℂ, ‖z‖ < ‖q‖⁻¹ ^ N → G M z = G N z := by
    intro N M hNM
    induction hNM with
    | refl => intro _ _; rfl
    | @step M hNM ih =>
      intro z hz
      have hle : ‖q‖⁻¹ ^ N ≤ ‖q‖⁻¹ ^ M :=
        pow_le_pow_right₀ (one_le_inv₀ hq0 |>.mpr (le_of_lt hq1)) hNM
      rw [hG_step M z (lt_of_lt_of_le hz hle), ih z hz]
  have hqinv_gt : 1 < ‖q‖⁻¹ := (one_lt_inv₀ hq0).mpr hq1
  have hexN : ∀ z : ℂ, ∃ N : ℕ, ‖z‖ < ‖q‖⁻¹ ^ N := fun z =>
    ((tendsto_pow_atTop_atTop_of_one_lt hqinv_gt).eventually_gt_atTop ‖z‖).exists
  let g : ℂ → ℂ := fun z => G (Nat.find (hexN z)) z
  have hg_eq : ∀ (N : ℕ) (z : ℂ), ‖z‖ < ‖q‖⁻¹ ^ N → g z = G N z := fun N z hz => by
    dsimp only [g]
    set k := Nat.find (hexN z)
    have hk : ‖z‖ < ‖q‖⁻¹ ^ k := Nat.find_spec (hexN z)
    rcases le_total k N with hle | hle
    · exact (hG_mono hle z hk).symm
    · exact hG_mono hle z hz
  refine ⟨g, ?_, ?_⟩
  · intro z0
    obtain ⟨N, hN⟩ := hexN z0
    have hball : Metric.ball (0 : ℂ) (‖q‖⁻¹ ^ N) ∈ 𝓝 z0 :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hN)
    refine (hG_mero N z0 hN).congr (nhdsWithin_le_nhds ?_)
    filter_upwards [hball] with z hz
    have hz' : ‖z‖ < ‖q‖⁻¹ ^ N := by simpa [Metric.mem_ball, dist_zero_right] using hz
    exact (hg_eq N z hz').symm
  · intro z hz
    exact hg_eq 0 z (by simpa using hz)

end OMA.S_mo_267841

theorem OMA.solution : type_of% @OMA.S_mo_267841.main := OMA.S_mo_267841.solution_aux
