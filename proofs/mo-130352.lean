import OMAStatements.S_mo_130352

open MeasureTheory Set Filter
open scoped ENNReal

namespace OMA.S_mo_130352

noncomputable def moDist : Measure ℝ := volume.restrict (Ioo 0 1)

noncomputable def moPay (w u : ℝ) : ℝ := max 0 (w + Real.log ((1 - u) / u))

lemma moPay_measurable (w : ℝ) : Measurable (moPay w) := by
  exact measurable_const.max (measurable_const.add (Real.measurable_log.comp ((measurable_const.sub measurable_id).div measurable_id)))

lemma moTail (w t : ℝ) (ht : 0 < t) :
    moDist {u | t < moPay w u} = ENNReal.ofReal (1 / (Real.exp (t - w) + 1)) := by
  let q := 1 / (Real.exp (t - w) + 1)
  have hq1 : q < 1 := by
    dsimp [q]
    rw [div_lt_iff₀ (by positivity)]
    linarith [Real.exp_pos (t - w)]
  have hm : MeasurableSet {u | t < moPay w u} :=
    (moPay_measurable w) measurableSet_Ioi
  have hs : {u | t < moPay w u} ∩ Ioo (0 : ℝ) 1 = Ioo 0 q := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨hu, hu0, hu1⟩
      refine ⟨hu0, ?_⟩
      have hh : t - w < Real.log ((1 - u) / u) := by
        rw [moPay, lt_max_iff] at hu
        rcases hu with h | h <;> linarith
      have hh' := (Real.lt_log_iff_exp_lt (by positivity : 0 < (1 - u) / u)).mp hh
      have he := (lt_div_iff₀ hu0).mp hh'
      apply (lt_div_iff₀ (by positivity : 0 < Real.exp (t - w) + 1)).mpr
      linarith only [he, show u * (Real.exp (t - w) + 1) = Real.exp (t - w) * u + u by ring]
    · rintro ⟨hu0, huq⟩
      have hu1 := huq.trans hq1
      refine ⟨?_, hu0, hu1⟩
      apply lt_of_lt_of_le _ (le_max_right _ _)
      have he := (lt_div_iff₀ (by positivity : 0 < Real.exp (t - w) + 1)).mp huq
      have hh' : Real.exp (t - w) < (1 - u) / u := by
        apply (lt_div_iff₀ hu0).mpr
        linarith only [he, show u * (Real.exp (t - w) + 1) = Real.exp (t - w) * u + u by ring]
      have hh := (Real.lt_log_iff_exp_lt (by positivity : 0 < (1 - u) / u)).mpr hh'
      linarith
  rw [moDist, Measure.restrict_apply hm, hs, Real.volume_Ioo, sub_zero]

noncomputable def moInt (p w : ℝ) := ∫ t in Ioi (0 : ℝ), t ^ (p - 1) / (Real.exp (t - w) + 1)

lemma moInt_integrable (p w : ℝ) (hp : 0 < p) :
    IntegrableOn (fun t : ℝ => t ^ (p - 1) / (Real.exp (t - w) + 1)) (Ioi 0) := by
  refine ((Real.GammaIntegral_convergent hp).const_mul (Real.exp w)).mono' ?_ ?_
  · exact (by fun_prop : Measurable (fun t : ℝ => t ^ (p - 1) / (Real.exp (t - w) + 1))).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have ht0 : 0 < t := ht
    have ht' : 0 ≤ t ^ (p - 1) := Real.rpow_nonneg ht0.le _
    rw [Real.norm_of_nonneg (div_nonneg ht' (by positivity))]
    change t ^ (p - 1) / (Real.exp (t - w) + 1) ≤ Real.exp w * (Real.exp (-t) * t ^ (p - 1))
    calc
      _ ≤ t ^ (p - 1) / Real.exp (t - w) := by gcongr; linarith
      _ = _ := by rw [div_eq_mul_inv, ← Real.exp_neg, ← mul_assoc, ← Real.exp_add]; rw [show w + -t = -(t-w) by ring]; ring

lemma moInt_nonneg (p w : ℝ) : 0 ≤ moInt p w := by
  apply integral_nonneg_of_ae
  filter_upwards [self_mem_ae_restrict (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  have ht0 : 0 < t := ht
  exact div_nonneg (Real.rpow_nonneg ht0.le _) (by positivity)

lemma moMoment (p w : ℝ) (hp : 0 < p) :
    (∫⁻ u, ENNReal.ofReal (moPay w u ^ p) ∂moDist) = ENNReal.ofReal (p * moInt p w) := by
  have hn : 0 ≤ᵐ[moDist] moPay w := Eventually.of_forall fun u => le_max_left _ _
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul moDist hn (moPay_measurable w).aemeasurable hp]
  rw [ENNReal.ofReal_mul hp.le, moInt, ofReal_integral_eq_lintegral_ofReal (moInt_integrable p w hp)]
  · congr 1
    apply lintegral_congr_ae
    filter_upwards [self_mem_ae_restrict (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have ht0 : 0 < t := ht
    rw [moTail w t ht0, ← ENNReal.ofReal_mul (by positivity), mul_comm, ← div_eq_mul_one_div]
  · filter_upwards [self_mem_ae_restrict (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have ht0 : 0 < t := ht
    exact div_nonneg (Real.rpow_nonneg ht0.le _) (by positivity)

lemma moENorm {r : ℝ} (hr : 0 ≤ r) : ‖r‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Real.norm_of_nonneg hr]

lemma moNorm (p w : ℝ) (hp : 0 < p) :
    eLpNorm' (moPay w) p moDist = ENNReal.ofReal ((p * moInt p w) ^ (1 / p)) := by
  have h (u : ℝ) : ‖moPay w u‖ₑ ^ p = ENNReal.ofReal (moPay w u ^ p) := by
    have hn : 0 ≤ moPay w u := le_max_left _ _
    rw [moENorm hn, ENNReal.ofReal_rpow_of_nonneg hn hp.le]
  rw [eLpNorm'_eq_lintegral_enorm]
  simp_rw [h]
  rw [moMoment p w hp, one_div, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hp.le (moInt_nonneg p w)) (by positivity)]

lemma moPay_comb (x y a b u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    moPay (a * x + b * y) u ≤ a * moPay x u + b * moPay y u := by
  unfold moPay
  apply max_le
  · positivity
  · let c := Real.log ((1 - u) / u)
    change a * x + b * y + c ≤ a * max 0 (x + c) + b * max 0 (y + c)
    calc
      _ = a * (x + c) + b * (y + c) := by
        linear_combination -c * hab
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)

lemma moConvex (p : ℝ) (hp : 1 ≤ p) :
    ConvexOn ℝ univ (fun w => (negPolylogNegExp p w) ^ (1 / p)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let M : ℝ → ℝ := fun w => (p * moInt p w) ^ (1 / p)
  have hM (w : ℝ) : 0 ≤ M w := Real.rpow_nonneg (mul_nonneg hp0.le (moInt_nonneg p w)) _
  have hN (w : ℝ) : eLpNorm' (moPay w) p moDist = ENNReal.ofReal (M w) := moNorm p w hp0
  have hconv : ConvexOn ℝ univ M := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    change M (a * x + b * y) ≤ a * M x + b * M y
    have hax := mul_nonneg ha (hM x)
    have hby := mul_nonneg hb (hM y)
    apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hax hby)).mp
    rw [ENNReal.ofReal_add hax hby, ENNReal.ofReal_mul ha,
      ENNReal.ofReal_mul hb, ← hN, ← hN, ← hN]
    have hmono : eLpNorm' (moPay (a * x + b * y)) p moDist ≤
        eLpNorm' (a • moPay x + b • moPay y) p moDist := by
      apply eLpNorm'_mono_enorm_ae hp0.le
      exact Eventually.of_forall fun u => by
        change ‖moPay (a * x + b * y) u‖ₑ ≤ ‖a * moPay x u + b * moPay y u‖ₑ
        have h₁ : 0 ≤ moPay (a * x + b * y) u := le_max_left _ _
        have h₂ := h₁.trans (moPay_comb x y a b u ha hb hab)
        rw [moENorm h₁, moENorm h₂]
        exact ENNReal.ofReal_le_ofReal (moPay_comb x y a b u ha hb hab)
    refine hmono.trans ?_
    have hx := (moPay_measurable x).aestronglyMeasurable (μ := moDist)
    have hy := (moPay_measurable y).aestronglyMeasurable (μ := moDist)
    have htri := eLpNorm'_add_le (hx.const_smul a) (hy.const_smul b) hp
    rw [eLpNorm'_const_smul a hp0, eLpNorm'_const_smul b hp0, moENorm ha, moENorm hb] at htri
    exact htri
  have hg := Real.Gamma_pos_of_pos hp0
  let c := 1 / (p * Real.Gamma p)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have he (w : ℝ) : (negPolylogNegExp p w) ^ (1 / p) = c ^ (1 / p) • M w := by
    have he' : negPolylogNegExp p w = c * (p * moInt p w) := by
      change moInt p w / Real.Gamma p = 1 / (p * Real.Gamma p) * (p * moInt p w)
      field_simp
    rw [he', Real.mul_rpow hc (mul_nonneg hp0.le (moInt_nonneg p w))]
    rfl
  simp_rw [he]
  exact hconv.smul (Real.rpow_nonneg hc _)

lemma moAsymptotic :
    ¬ (∀ (f : ℝ → ℝ) (c₁ c₂ : ℝ), 0 < c₁ → 0 < c₂ →
      Asymptotics.IsBigO atTop (fun w => f w - (c₁ * w + c₂ / w))
        (fun w => 1 / w ^ (2 : ℕ)) → ∃ W : ℝ, ConvexOn ℝ (Ici W) f) := by
  classical
  intro h
  let f : ℝ → ℝ := fun w => w + 1 / w - if ∃ k : ℕ, w = k then 1 / w ^ (2 : ℕ) else 0
  have hb : Asymptotics.IsBigO atTop (fun w => f w - (1 * w + 1 / w))
      (fun w => 1 / w ^ (2 : ℕ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    exact Eventually.of_forall fun w => by
      simp only [f, one_mul, sub_sub_cancel_left]
      split_ifs <;> simp
      positivity
  obtain ⟨W, hW⟩ := h f 1 1 zero_lt_one zero_lt_one hb
  obtain ⟨n, hn⟩ := exists_nat_gt (max W 1)
  have hWn : W < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hn1 : (1 : ℝ) < n := (le_max_right _ _).trans_lt hn
  let x : ℝ := n
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hy0 : 0 < x + 1 := by positivity
  have hm0 : 0 < x + 1/2 := by positivity
  have hm : ¬ ∃ k : ℕ, x + 1/2 = k := by
    rintro ⟨k, hk⟩
    have hnk : (n : ℝ) < k := by dsimp [x] at hk; linarith
    have hkn : (k : ℝ) < ↑(n + 1) := by push_cast; dsimp [x] at hk; linarith
    exact (Nat.not_lt_of_ge (Nat.succ_le_of_lt (Nat.cast_lt.mp hnk))) (Nat.cast_lt.mp hkn)
  have hx : ∃ k : ℕ, x = k := ⟨n, rfl⟩
  have hy : ∃ k : ℕ, x + 1 = k := ⟨n + 1, by push_cast; rfl⟩
  have hc : f ((1/2 : ℝ) • x + (1/2 : ℝ) • (x + 1)) ≤
      (1/2 : ℝ) • f x + (1/2 : ℝ) • f (x + 1) :=
    hW.2 (show W ≤ x from hWn.le) (show W ≤ x + 1 by dsimp [x]; linarith)
      (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show 1/2 * x + 1/2 * (x + 1) = x + 1/2 by ring] at hc
  simp only [f, if_neg hm, if_pos hx, if_pos hy, sub_zero] at hc
  have hrec : 1 / (x + 1) ≤ 1 / x := one_div_le_one_div_of_le hx0 (by linarith)
  have hgap : 1 / x - (1 / 2) * (1 / x ^ (2 : ℕ)) < 1 / (x + 1/2) := by
    have he : 1 / (x + 1/2) - (1 / x - (1 / 2) * (1 / x ^ (2 : ℕ))) = 1 / (4 * x ^ (2 : ℕ) * (x + 1/2)) := by
      field_simp
      ring
    have he' : 0 < 1 / (4 * x ^ (2 : ℕ) * (x + 1/2)) := by positivity
    linarith
  have hpos : 0 < 1 / (x + 1) ^ (2 : ℕ) := by positivity
  linarith

end OMA.S_mo_130352

theorem OMA.solution : type_of% @OMA.S_mo_130352.main := by
  exact ⟨OMA.S_mo_130352.moConvex, OMA.S_mo_130352.moAsymptotic⟩
