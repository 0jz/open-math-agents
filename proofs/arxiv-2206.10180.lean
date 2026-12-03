import OMAStatements.S_arxiv_2206_10180

open Real Filter Topology OMA.S_arxiv_2206_10180

noncomputable def gammaCore (t : ℝ) := Gamma (2*t)^2 / (Gamma t * Gamma (3*t))

theorem rho_core (p : ℝ) : rho p = 4 * gammaCore (1/p) - 3 := by
  unfold rho gammaCore
  simp only [div_eq_mul_inv, one_mul, mul_assoc]

theorem rho_mono_core (h : StrictAntiOn gammaCore (Set.Ioi 0)) : StrictMonoOn rho (Set.Ici 1) := by
  intro a ha b hb hab
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb' := ha'.trans hab
  have hi := h (show 1/b ∈ Set.Ioi 0 by exact one_div_pos.mpr hb') (show 1/a ∈ Set.Ioi 0 by exact one_div_pos.mpr ha') (one_div_lt_one_div_of_lt ha' hab)
  rw [rho_core, rho_core]; linarith

open Real Filter Topology OMA.S_arxiv_2206_10180

def PredType :=
  Tendsto (fun p : ℝ => gammaCore (1 / p)) (𝓝[>] 1) (𝓝 (1 / 2 : ℝ)) ∧
  Tendsto (fun p : ℝ => gammaCore (1 / p)) atTop (𝓝 (3 / 4 : ℝ)) ∧
  StrictAntiOn gammaCore (Set.Ioi 0)

theorem gammaCore_pos {t : ℝ} (ht : 0 < t) : 0 < gammaCore t := by
  unfold gammaCore
  have h1 : 0 < Real.Gamma (2 * t) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma t := Real.Gamma_pos_of_pos ht
  have h3 : 0 < Real.Gamma (3 * t) := Real.Gamma_pos_of_pos (by positivity)
  positivity

theorem main_of_pred_proposition_section_2_l_p_n (h : PredType) :
    Tendsto rho (𝓝[>] 1) (𝓝 (-1)) ∧ Tendsto rho atTop (𝓝 0) ∧
      StrictMonoOn rho (Set.Ici 1) := by
  rcases h with ⟨hA, hB, hm⟩
  have hA2 := (hA.const_mul (4 : ℝ)).sub_const 3
  have hB2 := (hB.const_mul (4 : ℝ)).sub_const 3
  have hfun : rho = (fun x : ℝ => 4 * gammaCore (1 / x) - 3) := by
    funext x
    exact rho_core x
  refine ⟨?_, ?_, rho_mono_core hm⟩
  · rw [hfun]
    convert hA2 using 1 <;> norm_num
  · rw [hfun]
    convert hB2 using 1 <;> norm_num

theorem gammaCore_one : gammaCore 1 = (1 / 2 : ℝ) := by
  unfold gammaCore
  have h3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one]
    · rw [Real.Gamma_two]
      norm_num
    · norm_num
  rw [show (2 * (1 : ℝ)) = 2 by norm_num, show (3 * (1 : ℝ)) = 3 by norm_num,
    Real.Gamma_two, Real.Gamma_one, h3]
  norm_num

theorem gamma_denominator_pos {t : ℝ} (ht : 0 < t) :
    0 < Real.Gamma t * Real.Gamma (3 * t) := by
  exact mul_pos (Real.Gamma_pos_of_pos ht) (Real.Gamma_pos_of_pos (by positivity))

theorem gamma_denominator_ne_zero {t : ℝ} (ht : 0 < t) :
    Real.Gamma t * Real.Gamma (3 * t) ≠ 0 := by
  exact ne_of_gt (gamma_denominator_pos ht)

noncomputable def gamFac (k : ℕ) (t : ℝ) := (t + k) * (3*t + k) / (2*t+k)^2

theorem gamFac_pos (k : ℕ) {t : ℝ} (ht : 0 < t) : 0 < gamFac k t := by unfold gamFac; positivity

theorem gamFac_alt (k : ℕ) {t : ℝ} (ht : 0 < t) : gamFac k t = 1 - (t/(2*t+k))^2 := by
  unfold gamFac
  have hk : 0 < 2*t + k := by positivity
  field_simp
  ring

open Real Filter Topology

theorem gContin {s : ℝ} (hs : 0 < s) : ContinuousAt Gamma s :=
  (Real.differentiableAt_Gamma (fun m => by have := Nat.cast_nonneg (α := ℝ) m; linarith)).continuousAt

theorem core_shift {t : ℝ} (ht : 0 < t) : gammaCore t = 3 / 4 * Gamma (2*t+1)^2 / (Gamma (t+1) * Gamma (3*t+1)) := by
  rw [Gamma_add_one (show 2*t ≠ 0 by positivity), Gamma_add_one ht.ne', Gamma_add_one (show 3*t ≠ 0 by positivity)]
  unfold gammaCore
  field_simp [ht.ne', (Gamma_pos_of_pos ht).ne', (Gamma_pos_of_pos (show 0 < 3*t by positivity)).ne'] <;> ring

theorem core_lim_one : Tendsto (fun p : ℝ => gammaCore (1/p)) (𝓝[>] 1) (𝓝 (1/2)) := by
  have hh : ContinuousAt gammaCore 1 := by
    unfold gammaCore
    apply ContinuousAt.div
    · apply ContinuousAt.pow
      exact (gContin (by norm_num : 0 < 2*(1:ℝ))).comp (by fun_prop : ContinuousAt (fun t : ℝ => 2*t) 1)
    · apply ContinuousAt.mul (gContin zero_lt_one)
      exact (gContin (by norm_num : 0 < 3*(1:ℝ))).comp (by fun_prop : ContinuousAt (fun t : ℝ => 3*t) 1)
    · exact gamma_denominator_ne_zero zero_lt_one
  rw [← gammaCore_one]
  apply hh.tendsto.comp
  have h : ContinuousAt (fun p : ℝ => 1 / p) 1 := by fun_prop (disch := norm_num)
  simpa only [div_one] using (h.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (1:ℝ) ≤ 𝓝 1))

theorem gamFac_zero {t : ℝ} (ht : 0 < t) : gamFac 0 t = 3 / 4 := by
  simp [gamFac]
  field_simp
  ring

theorem inv_atTop_pos : Tendsto (fun p : ℝ => 1 / p) atTop (𝓝 0) := by
  simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun p : ℝ => p⁻¹) atTop (𝓝 0))

theorem inv_atTop_eventually_pos : ∀ᶠ p : ℝ in atTop, 0 < 1 / p := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  positivity

theorem gamFac_strict {k : ℕ} (hk : 0 < k) {s t : ℝ} (hs : 0 < s) (hst : s < t) : gamFac k t < gamFac k s := by
  have ht := hs.trans hst
  rw [gamFac_alt k ht, gamFac_alt k hs]
  have h : s / (2*s+k) < t / (2*t+k) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    have h' : (0:ℝ) < k := by exact_mod_cast hk
    nlinarith [mul_pos (sub_pos.mpr hst) h']
  have hp : 0 < s / (2*s+k) := by positivity
  nlinarith [sq_pos_of_pos (sub_pos.mpr h), mul_pos hp (sub_pos.mpr h)]

theorem gamFac_all_le (k : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s < t) : gamFac k t ≤ gamFac k s := by
  cases k with
  | zero => rw [gamFac_zero (hs.trans hst), gamFac_zero hs]
  | succ n => exact (gamFac_strict (Nat.succ_pos n) hs hst).le

section
open Real Filter Topology OMA.S_arxiv_2206_10180
open Real Filter Topology
open OMA.S_arxiv_2206_10180
theorem core_lim_infty : Tendsto (fun p : ℝ => gammaCore (1/p)) atTop (𝓝 (3/4 : ℝ)) := by
  have L (a : ℝ) : Tendsto (fun p : ℝ => Gamma (a*(1/p)+1)) atTop (𝓝 1) := by
    have H := (tendsto_const_nhds (x := a)).mul inv_atTop_pos
    have K := H.add (tendsto_const_nhds (x := (1:ℝ)))
    have Q := (gContin (s := 1) (by norm_num)).tendsto.comp (show Tendsto _ _ (𝓝 (1:ℝ)) from by simpa using K)
    simpa [Function.comp_def] using Q
  have Q := ((tendsto_const_nhds (x := (3/4:ℝ))).mul ((L 2).pow 2)).div ((L 1).mul (L 3)) (by norm_num)
  have Q' : Tendsto (fun p : ℝ => 3/4 * Gamma (2*(1/p)+1)^2 / (Gamma (1/p+1)*Gamma (3*(1/p)+1))) atTop (𝓝 (3/4:ℝ)) := by
    convert Q using 1 <;> ext p <;> simp [Pi.div_apply]
  apply Q'.congr'
  filter_upwards [inv_atTop_eventually_pos] with p hp using (core_shift hp).symm
end

section
open Real Filter Topology OMA.S_arxiv_2206_10180
open Real Filter Topology
open OMA.S_arxiv_2206_10180
theorem gamFac_strict_one {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    gamFac 1 t < gamFac 1 s := by
  exact gamFac_strict (by norm_num) hs hst
end

section
open Real Filter Topology OMA.S_arxiv_2206_10180
open Real Filter Topology
open OMA.S_arxiv_2206_10180
end

section
open Real Filter Topology OMA.S_arxiv_2206_10180
open Real Filter Topology
open OMA.S_arxiv_2206_10180
open Filter Topology
theorem gam_prod_compare {s t : ℝ} (hs : 0 < s) (hst : s < t) (n : ℕ) :
    (∏ k ∈ Finset.range (n+2), gamFac k t) * gamFac 1 s ≤
    (∏ k ∈ Finset.range (n+2), gamFac k s) * gamFac 1 t := by
  have ht := hs.trans hst
  induction n with
  | zero => simp [Finset.prod_range_succ, gamFac_zero ht, gamFac_zero hs, mul_right_comm]
  | succ n ih =>
    rw [Nat.succ_add, Finset.prod_range_succ (fun k => gamFac k t) (n+2), Finset.prod_range_succ (fun k => gamFac k s) (n+2)]
    rw [mul_right_comm _ _ (gamFac 1 s), mul_right_comm _ _ (gamFac 1 t)]
    apply mul_le_mul ih (gamFac_all_le _ hs hst) (gamFac_pos _ ht).le
    exact mul_nonneg (Finset.prod_nonneg (fun i _ => (gamFac_pos i hs).le)) (gamFac_pos 1 ht).le
end

section
open Real Filter Topology OMA.S_arxiv_2206_10180
open Real Filter Topology
open OMA.S_arxiv_2206_10180
open Filter Topology
theorem gam_ratio_seq {t : ℝ} (ht : 0 < t) : Tendsto (fun n => (GammaSeq (2*t) n)^2 / (GammaSeq t n * GammaSeq (3*t) n)) atTop (𝓝 (gammaCore t)) := by
  exact ((GammaSeq_tendsto_Gamma (2*t)).pow 2).div ((GammaSeq_tendsto_Gamma t).mul (GammaSeq_tendsto_Gamma (3*t))) (gamma_denominator_ne_zero ht)
end

section
open Real Filter Topology OMA.S_arxiv_2206_10180
open Real Filter Topology
open OMA.S_arxiv_2206_10180
open Filter Topology
theorem gam_rpow_cancel {n t : ℝ} (hn : 0 < n) : (n^(2*t))^2 = n^t * n^(3*t) := by
  rw [sq, ← Real.rpow_add hn, ← Real.rpow_add hn]
  congr 1
  ring
end

theorem prod_gamFac_expand (n : ℕ) (t : ℝ) : (∏ k ∈ Finset.range n, gamFac k t) = (∏ k ∈ Finset.range n, (t + k)) * (∏ k ∈ Finset.range n, (3*t + k)) / (∏ k ∈ Finset.range n, (2*t + k))^2 := by
  simp only [gamFac, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]

theorem gamSeq_prod_eq {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) : (GammaSeq (2*t) n)^2 / (GammaSeq t n * GammaSeq (3*t) n) = ∏ k ∈ Finset.range (n+1), gamFac k t := by
  rw [prod_gamFac_expand]
  unfold GammaSeq
  have hprod (a : ℝ) (ha : 0 < a) : (∏ k ∈ Finset.range (n+1), (a+k)) ≠ 0 := (Finset.prod_pos (fun k _ => by positivity)).ne'
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hpow (a : ℝ) : (n : ℝ)^a ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
  field_simp [hprod t ht, hprod (3*t) (by positivity), hprod (2*t) (by positivity), hpow, hfac]
  ring_nf
  simpa only [mul_comm t 2, mul_comm t 3] using (gam_rpow_cancel (t := t) hn')

section
open Real Filter Topology OMA.S_arxiv_2206_10180
open Real Filter Topology
open OMA.S_arxiv_2206_10180
open Filter Topology
end

section
open Real Filter Topology OMA.S_arxiv_2206_10180
open Real Filter Topology
theorem facProd_lim2 {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => ∏ k ∈ Finset.range (n+2), gamFac k t) atTop (𝓝 (gammaCore t)) := by
  have hshift : Tendsto (fun n : ℕ => n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  exact ((gam_ratio_seq ht).comp hshift).congr (fun n => gamSeq_prod_eq (Nat.succ_pos n) ht)
end

section
open Real Filter Topology OMA.S_arxiv_2206_10180
open Real Filter Topology
end

open Real Filter Topology OMA.S_arxiv_2206_10180

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_10180.main := by
  apply main_of_pred_proposition_section_2_l_p_n
  refine ⟨core_lim_one, core_lim_infty, ?_⟩
  intro s hs t ht hst
  change 0 < s at hs
  change 0 < t at ht
  have h : gammaCore t * gamFac 1 s ≤ gammaCore s * gamFac 1 t :=
    le_of_tendsto_of_tendsto ((facProd_lim2 ht).mul_const (gamFac 1 s))
      ((facProd_lim2 hs).mul_const (gamFac 1 t)) (Eventually.of_forall (gam_prod_compare hs hst))
  have h' := mul_lt_mul_of_pos_left (gamFac_strict_one hs hst) (gammaCore_pos hs)
  exact lt_of_mul_lt_mul_right (h.trans_lt h') (gamFac_pos 1 hs).le
