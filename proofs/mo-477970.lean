import OMAStatements.S_mo_477970
import Mathlib

namespace OMA.Mo477970

open OMA.S_mo_477970 MeasureTheory Filter Topology

instance muFinite : IsFiniteMeasure μ := by
  unfold μ
  infer_instance

/-- The averaging functionals. -/
noncomputable def aSeq (n : ℕ) (f : ℝ →ₘ[μ] ℝ) : ℝ :=
  Real.exp ((n : ℝ) + 1) / ((n : ℝ) + 2) *
    ∫ x in Set.Ioc (0 : ℝ) (Real.exp (-((n : ℝ) + 1))), (f : ℝ → ℝ) x ∂μ

lemma aSeq_add (n : ℕ) (f g : ℝ →ₘ[μ] ℝ) (hf : Integrable f μ) (hg : Integrable g μ) :
    aSeq n (f + g) = aSeq n f + aSeq n g := by
  unfold aSeq
  rw [← mul_add, ← integral_add hf.integrableOn hg.integrableOn]
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_add f g))

lemma aSeq_smul (n : ℕ) (c : ℝ) (f : ℝ →ₘ[μ] ℝ) : aSeq n (c • f) = c * aSeq n f := by
  unfold aSeq
  rw [mul_left_comm c, ← integral_const_mul c]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (AEEqFun.coeFn_smul c f)] with x hx
  simp [hx]

lemma aSeq_zero (n : ℕ) : aSeq n (0 : ℝ →ₘ[μ] ℝ) = 0 := by
  have := aSeq_smul n 0 (0 : ℝ →ₘ[μ] ℝ)
  simpa using this

/-- The subspace on which the ultrafilter limit exists. -/
noncomputable def pSub : Submodule ℝ (ℝ →ₘ[μ] ℝ) where
  carrier := {f | Integrable f μ ∧
    ∃ L, Tendsto (fun n => aSeq n f) (hyperfilter ℕ : Filter ℕ) (𝓝 L)}
  add_mem' := by
    rintro f g ⟨hf, Lf, hLf⟩ ⟨hg, Lg, hLg⟩
    refine ⟨(hf.add hg).congr (AEEqFun.coeFn_add f g).symm, Lf + Lg, ?_⟩
    exact (hLf.add hLg).congr (fun n => (aSeq_add n f g hf hg).symm)
  zero_mem' := by
    refine ⟨(integrable_zero ℝ ℝ μ).congr (AEEqFun.coeFn_zero).symm, 0, ?_⟩
    simp only [aSeq_zero]
    exact tendsto_const_nhds
  smul_mem' := by
    rintro c f ⟨hf, L, hL⟩
    refine ⟨(hf.smul c).congr (AEEqFun.coeFn_smul c f).symm, c * L, ?_⟩
    exact (hL.const_mul c).congr (fun n => (aSeq_smul n c f).symm)

noncomputable def psi : pSub →ₗ[ℝ] ℝ where
  toFun f := limUnder (hyperfilter ℕ : Filter ℕ) (fun n => aSeq n f.1)
  map_add' := by
    intro x y
    obtain ⟨Lx, hLx⟩ := x.2.2
    obtain ⟨Ly, hLy⟩ := y.2.2
    rw [hLx.limUnder_eq, hLy.limUnder_eq]
    exact ((hLx.add hLy).congr (fun n => (aSeq_add n x.1 y.1 x.2.1 y.2.1).symm)).limUnder_eq
  map_smul' := by
    intro c x
    obtain ⟨Lx, hLx⟩ := x.2.2
    rw [hLx.limUnder_eq]
    exact ((hLx.const_mul c).congr (fun n => (aSeq_smul n c x.1).symm)).limUnder_eq

lemma exists_phi : ∃ φ : (ℝ →ₘ[μ] ℝ) →ₗ[ℝ] ℝ,
    ∀ (f : ℝ →ₘ[μ] ℝ) (L : ℝ), Integrable f μ →
      Tendsto (fun n => aSeq n f) (hyperfilter ℕ : Filter ℕ) (𝓝 L) → φ f = L := by
  obtain ⟨φ, hφ⟩ := psi.exists_extend
  refine ⟨φ, fun f L hf hL => ?_⟩
  have h := LinearMap.congr_fun hφ ⟨f, hf, L, hL⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
  rw [h]
  exact hL.limUnder_eq

lemma ultra_lim (a : ℕ → ℝ) (M : ℝ) (h : ∀ n, |a n| ≤ M) :
    ∃ L, Tendsto a (hyperfilter ℕ : Filter ℕ) (𝓝 L) ∧ |L| ≤ M := by
  have hc : IsCompact (Set.Icc (-M) M) := isCompact_Icc
  obtain ⟨L, hL, hle⟩ := isCompact_iff_ultrafilter_le_nhds'.mp hc ((hyperfilter ℕ).map a) (by
    rw [Ultrafilter.mem_map]
    exact Filter.univ_mem' (fun n => abs_le.mp (h n)))
  exact ⟨L, hle, abs_le.mpr hL⟩

lemma hyper_le : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact hyperfilter_le_cofinite

lemma pt_bound (y k s : ℝ) (hk : 0 < k) (hs : 0 ≤ s) :
    |y| ≤ k * Real.exp (-s) * Φ (y / k) + k * s := by
  unfold Φ
  rw [abs_div, abs_of_pos hk]
  set t := |y| / k with ht
  have hy : |y| = k * t := by rw [ht]; field_simp
  have h1 : t - s + 1 ≤ Real.exp (t - s) := Real.add_one_le_exp _
  have h2 : Real.exp (t - s) = Real.exp t * Real.exp (-s) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have h3 : Real.exp (-s) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  rw [hy]
  have h4 : t ≤ Real.exp (-s) * (Real.exp t - 1) + s := by nlinarith
  calc k * t ≤ k * (Real.exp (-s) * (Real.exp t - 1) + s) :=
        mul_le_mul_of_nonneg_left h4 hk.le
    _ = _ := by ring

lemma Phi_nonneg (y : ℝ) : 0 ≤ Φ y := by
  unfold Φ
  linarith [Real.add_one_le_exp |y|, abs_nonneg y]

lemma key_bound (f : ℝ →ₘ[μ] ℝ) (k : ℝ) (hk : k ∈ lux f) (s : ℝ) (hs : 0 ≤ s) (S : Set ℝ) :
    ∫⁻ x in S, ‖(f : ℝ → ℝ) x‖ₑ ∂μ ≤
      ENNReal.ofReal (k * Real.exp (-s)) + ENNReal.ofReal (k * s) * μ S := by
  obtain ⟨hk0, hk1⟩ := hk
  have hpt : ∀ x, ‖(f : ℝ → ℝ) x‖ₑ ≤ ENNReal.ofReal (k * Real.exp (-s)) *
      ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k)) + ENNReal.ofReal (k * s) := by
    intro x
    have hΦ : 0 ≤ Φ ((f : ℝ → ℝ) x / k) := Phi_nonneg _
    have hA : 0 ≤ k * Real.exp (-s) := by positivity
    rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_add (mul_nonneg hA hΦ) (by positivity),
      Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (pt_bound _ k s hk0 hs)
  calc ∫⁻ x in S, ‖(f : ℝ → ℝ) x‖ₑ ∂μ
      ≤ ∫⁻ x in S, (ENNReal.ofReal (k * Real.exp (-s)) *
          ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k)) + ENNReal.ofReal (k * s)) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (k * Real.exp (-s)) *
          ∫⁻ x in S, ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k)) ∂μ
          + ENNReal.ofReal (k * s) * μ S := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
    _ ≤ ENNReal.ofReal (k * Real.exp (-s)) * 1 + ENNReal.ofReal (k * s) * μ S := by
        gcongr
        exact (setLIntegral_le_lintegral _ _).trans hk1
    _ = _ := by rw [mul_one]

lemma lux_integrable (f : ℝ →ₘ[μ] ℝ) (k : ℝ) (hk : k ∈ lux f) : Integrable f μ := by
  refine ⟨f.aestronglyMeasurable, ?_⟩
  have h := key_bound f k hk 0 le_rfl Set.univ
  rw [Measure.restrict_univ] at h
  have h' : ∫⁻ x, ‖(f : ℝ → ℝ) x‖ₑ ∂μ ≤ ENNReal.ofReal k := by simpa using h
  exact lt_of_le_of_lt h' ENNReal.ofReal_lt_top

lemma mu_Ioc (n : ℕ) : μ (Set.Ioc (0 : ℝ) (Real.exp (-((n : ℝ) + 1)))) =
    ENNReal.ofReal (Real.exp (-((n : ℝ) + 1))) := by
  unfold μ
  rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr, Real.volume_Ioc, sub_zero]
  intro x hx
  refine ⟨hx.1.le, hx.2.trans (Real.exp_le_one_iff.mpr ?_)⟩
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma int_bound (f : ℝ →ₘ[μ] ℝ) (k : ℝ) (hk : k ∈ lux f) (n : ℕ) :
    |∫ x in Set.Ioc (0 : ℝ) (Real.exp (-((n : ℝ) + 1))), (f : ℝ → ℝ) x ∂μ| ≤
      k * ((n : ℝ) + 2) * Real.exp (-((n : ℝ) + 1)) := by
  have hk0 : 0 < k := hk.1
  have hs0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h1 := enorm_integral_le_lintegral_enorm
    (μ := μ.restrict (Set.Ioc (0 : ℝ) (Real.exp (-((n : ℝ) + 1))))) (fun x => (f : ℝ → ℝ) x)
  have h2 := key_bound f k hk ((n : ℝ) + 1) hs0 (Set.Ioc (0 : ℝ) (Real.exp (-((n : ℝ) + 1))))
  rw [mu_Ioc n] at h2
  have h3 : ENNReal.ofReal (k * Real.exp (-((n : ℝ) + 1))) +
      ENNReal.ofReal (k * ((n : ℝ) + 1)) * ENNReal.ofReal (Real.exp (-((n : ℝ) + 1))) =
      ENNReal.ofReal (k * ((n : ℝ) + 2) * Real.exp (-((n : ℝ) + 1))) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have h4 := h1.trans (h2.trans_eq h3)
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  exact h4

lemma aSeq_bound (f : ℝ →ₘ[μ] ℝ) (k : ℝ) (hk : k ∈ lux f) (n : ℕ) : |aSeq n f| ≤ k := by
  have h := int_bound f k hk n
  unfold aSeq
  rw [abs_mul, abs_of_pos (by positivity)]
  calc Real.exp ((n : ℝ) + 1) / ((n : ℝ) + 2) *
        |∫ x in Set.Ioc (0 : ℝ) (Real.exp (-((n : ℝ) + 1))), (f : ℝ → ℝ) x ∂μ|
      ≤ Real.exp ((n : ℝ) + 1) / ((n : ℝ) + 2) *
        (k * ((n : ℝ) + 2) * Real.exp (-((n : ℝ) + 1))) := by gcongr
    _ = k := by
        rw [Real.exp_neg]
        field_simp

lemma lux_of_bdd (f : ℝ →ₘ[μ] ℝ) (hb : ∀ᵐ x ∂μ, |(f : ℝ → ℝ) x| ≤ 1) :
    (1 / Real.log 2) ∈ lux f := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨by positivity, ?_⟩
  calc ∫⁻ x, ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / (1 / Real.log 2))) ∂μ
      ≤ ∫⁻ _, 1 ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hb] with x hx
        rw [ENNReal.ofReal_le_one]
        unfold Φ
        have h1 : |(f : ℝ → ℝ) x / (1 / Real.log 2)| ≤ Real.log 2 := by
          rw [div_div_eq_mul_div, div_one, abs_mul, abs_of_pos hl]
          nlinarith [abs_nonneg ((f : ℝ → ℝ) x)]
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log (by norm_num)] at h2
        linarith
    _ = μ Set.univ := by simp
    _ ≤ 1 := by
        unfold μ
        simp

lemma aSeq_bdd (f : ℝ →ₘ[μ] ℝ) (hb : ∀ᵐ x ∂μ, |(f : ℝ → ℝ) x| ≤ 1) (n : ℕ) :
    |aSeq n f| ≤ 1 / ((n : ℝ) + 1) := by
  have h1 := enorm_integral_le_lintegral_enorm
    (μ := μ.restrict (Set.Ioc (0 : ℝ) (Real.exp (-((n : ℝ) + 1))))) (fun x => (f : ℝ → ℝ) x)
  have h2 : ∫⁻ x in Set.Ioc (0 : ℝ) (Real.exp (-((n : ℝ) + 1))), ‖(f : ℝ → ℝ) x‖ₑ ∂μ ≤
      ENNReal.ofReal (Real.exp (-((n : ℝ) + 1))) := by
    calc ∫⁻ x in Set.Ioc (0 : ℝ) (Real.exp (-((n : ℝ) + 1))), ‖(f : ℝ → ℝ) x‖ₑ ∂μ
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) (Real.exp (-((n : ℝ) + 1))), 1 ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_of_ae hb] with x hx
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_one.mpr hx
      _ = _ := by rw [setLIntegral_const, one_mul, mu_Ioc]
  have h4 := h1.trans h2
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at h4
  unfold aSeq
  rw [abs_mul, abs_of_pos (by positivity)]
  calc Real.exp ((n : ℝ) + 1) / ((n : ℝ) + 2) *
        |∫ x in Set.Ioc (0 : ℝ) (Real.exp (-((n : ℝ) + 1))), (f : ℝ → ℝ) x ∂μ|
      ≤ Real.exp ((n : ℝ) + 1) / ((n : ℝ) + 2) * Real.exp (-((n : ℝ) + 1)) := by gcongr
    _ = 1 / ((n : ℝ) + 2) := by
        rw [Real.exp_neg]
        field_simp
    _ ≤ 1 / ((n : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith

/-- The unbounded test function `-log x`. -/
noncomputable def f0 : ℝ →ₘ[μ] ℝ :=
  AEEqFun.mk (fun x => -Real.log x) Real.measurable_log.neg.aestronglyMeasurable

lemma mu_eq : μ = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  unfold μ
  exact (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm

lemma f0_lux : (2 : ℝ) ∈ lux f0 := by
  refine ⟨by norm_num, ?_⟩
  have hII : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hI : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2) : ℝ) - 1) (Set.Ioc 0 1) volume :=
    hII.1.sub (integrableOn_const (by simp))
  have hnn : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ x ^ (-(1 / 2) : ℝ) - 1 := by
    intro x hx
    have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2
      (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
    linarith
  have hmem : ∀ᵐ x ∂μ, x ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [mu_eq]
    exact ae_restrict_mem measurableSet_Ioc
  have hf0 : (f0 : ℝ → ℝ) =ᵐ[μ] fun x => -Real.log x := AEEqFun.coeFn_mk _ _
  calc ∫⁻ x, ENNReal.ofReal (Φ ((f0 : ℝ → ℝ) x / 2)) ∂μ
      = ∫⁻ x, ENNReal.ofReal (x ^ (-(1 / 2) : ℝ) - 1) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hmem, hf0] with x hx hfx
        congr 1
        unfold Φ
        rw [hfx]
        have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2
        rw [abs_of_nonneg (by linarith), Real.rpow_def_of_pos hx.1]
        congr 2
        ring
    _ = ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ (-(1 / 2) : ℝ) - 1) := by rw [mu_eq]
    _ = ENNReal.ofReal (∫ x in Set.Ioc (0 : ℝ) 1, (x ^ (-(1 / 2) : ℝ) - 1)) :=
        (ofReal_integral_eq_lintegral_ofReal hI
          ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hnn))).symm
    _ ≤ 1 := by
        rw [ENNReal.ofReal_le_one, ← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_sub hII intervalIntegrable_const, integral_rpow (by norm_num)]
        norm_num

lemma f0_lower (n : ℕ) : (1 / 2 : ℝ) ≤ aSeq n f0 := by
  have hint : Integrable f0 μ := lux_integrable f0 2 f0_lux
  have hf0 : (f0 : ℝ → ℝ) =ᵐ[μ] fun x => -Real.log x := AEEqFun.coeFn_mk _ _
  have h1 : ((n : ℝ) + 1) * Real.exp (-((n : ℝ) + 1)) ≤
      ∫ x in Set.Ioc (0 : ℝ) (Real.exp (-((n : ℝ) + 1))), (f0 : ℝ → ℝ) x ∂μ := by
    have hc : ∫ _ in Set.Ioc (0 : ℝ) (Real.exp (-((n : ℝ) + 1))), ((n : ℝ) + 1) ∂μ =
        ((n : ℝ) + 1) * Real.exp (-((n : ℝ) + 1)) := by
      rw [setIntegral_const, Measure.real, mu_Ioc, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        smul_eq_mul, mul_comm]
    rw [← hc]
    apply integral_mono_ae (integrable_const _) hint.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hf0] with x hx hfx
    rw [hfx]
    have h := Real.log_le_log hx.1 hx.2
    rw [Real.log_exp] at h
    show (n : ℝ) + 1 ≤ -Real.log x
    linarith
  unfold aSeq
  have e : Real.exp ((n : ℝ) + 1) / ((n : ℝ) + 2) *
      (((n : ℝ) + 1) * Real.exp (-((n : ℝ) + 1))) = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
    rw [Real.exp_neg]
    field_simp
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (1 / 2 : ℝ) ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
    _ = Real.exp ((n : ℝ) + 1) / ((n : ℝ) + 2) *
        (((n : ℝ) + 1) * Real.exp (-((n : ℝ) + 1))) := e.symm
    _ ≤ _ := by gcongr

end OMA.Mo477970

open OMA.S_mo_477970 OMA.Mo477970 MeasureTheory Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477970.main) := by
  intro hmain
  obtain ⟨φ, hφ⟩ := exists_phi
  -- boundedness of φ
  have hbd : ∀ f : ℝ →ₘ[μ] ℝ, ∀ k, k ∈ lux f → |φ f| ≤ k := by
    intro f k hk
    obtain ⟨L, hL, hLk⟩ := ultra_lim (fun n => aSeq n f) k (aSeq_bound f k hk)
    rw [hφ f L (lux_integrable f k hk) hL]
    exact hLk
  obtain ⟨g, -, hg⟩ := hmain φ ⟨1, fun f hf => by
    rw [one_mul]
    exact le_csInf hf (fun k hk => hbd f k hk)⟩
  -- φ vanishes on functions bounded by one
  have hvan : ∀ f : ℝ →ₘ[μ] ℝ, (∀ᵐ x ∂μ, |(f : ℝ → ℝ) x| ≤ 1) → φ f = 0 := by
    intro f hb
    apply hφ f 0 (lux_integrable f _ (lux_of_bdd f hb))
    apply Tendsto.mono_left _ hyper_le
    apply squeeze_zero_norm (fun n => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.norm_eq_abs]
    exact aSeq_bdd f hb n
  -- φ f0 is at least one half
  have hf0 : (1 / 2 : ℝ) ≤ φ f0 := by
    obtain ⟨L, hL, -⟩ := ultra_lim (fun n => aSeq n f0) 2 (aSeq_bound f0 2 f0_lux)
    rw [hφ f0 L (lux_integrable f0 2 f0_lux) hL]
    exact ge_of_tendsto' hL f0_lower
  -- test g against g / (1 + g^2)
  have hcont : Continuous (fun t : ℝ => t / (1 + t ^ 2)) :=
    continuous_id.div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
  have hf1 : (AEEqFun.comp (fun t : ℝ => t / (1 + t ^ 2)) hcont g : ℝ → ℝ) =ᵐ[μ]
      fun x => (g : ℝ → ℝ) x / (1 + (g : ℝ → ℝ) x ^ 2) := AEEqFun.coeFn_comp _ hcont g
  have hb1 : ∀ᵐ x ∂μ, |(AEEqFun.comp (fun t : ℝ => t / (1 + t ^ 2)) hcont g : ℝ → ℝ) x| ≤ 1 := by
    filter_upwards [hf1] with x hx
    rw [hx, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + (g : ℝ → ℝ) x ^ 2),
      div_le_one (by positivity)]
    nlinarith [abs_nonneg ((g : ℝ → ℝ) x), sq_abs ((g : ℝ → ℝ) x),
      sq_nonneg (|(g : ℝ → ℝ) x| - 1)]
  have h0 := hg _ ⟨_, lux_of_bdd _ hb1⟩
  rw [hvan _ hb1] at h0
  have heq : (fun x => (AEEqFun.comp (fun t : ℝ => t / (1 + t ^ 2)) hcont g : ℝ → ℝ) x *
      (g : ℝ → ℝ) x) =ᵐ[μ] fun x => (g : ℝ → ℝ) x ^ 2 / (1 + (g : ℝ → ℝ) x ^ 2) := by
    filter_upwards [hf1] with x hx
    rw [hx]
    ring
  rw [integral_congr_ae heq] at h0
  have hmeas : AEStronglyMeasurable
      (fun x => (g : ℝ → ℝ) x ^ 2 / (1 + (g : ℝ → ℝ) x ^ 2)) μ :=
    ((AEEqFun.aestronglyMeasurable _).mul g.aestronglyMeasurable).congr heq
  have hint : Integrable (fun x => (g : ℝ → ℝ) x ^ 2 / (1 + (g : ℝ → ℝ) x ^ 2)) μ := by
    apply Integrable.of_bound hmeas 1
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith
  have hnn : 0 ≤ᵐ[μ] fun x => (g : ℝ → ℝ) x ^ 2 / (1 + (g : ℝ → ℝ) x ^ 2) := by
    filter_upwards with x
    positivity
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0.symm
  have hg0 : ∀ᵐ x ∂μ, (g : ℝ → ℝ) x = 0 := by
    filter_upwards [hz] with x hx
    have h1 : (g : ℝ → ℝ) x ^ 2 / (1 + (g : ℝ → ℝ) x ^ 2) = 0 := hx
    rw [div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp h1
    · exfalso
      have : (0 : ℝ) < 1 + (g : ℝ → ℝ) x ^ 2 := by positivity
      linarith
  have h2 := hg f0 ⟨2, f0_lux⟩
  have h3 : ∫ x, (f0 : ℝ → ℝ) x * (g : ℝ → ℝ) x ∂μ = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [hg0] with x hx
      rw [hx, mul_zero]
  rw [h3] at h2
  linarith
