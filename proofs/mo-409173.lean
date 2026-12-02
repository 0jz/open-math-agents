import OMAStatements.S_mo_409173
import Mathlib

open OMA.S_mo_409173 MeasureTheory Filter Topology
open scoped ENNReal NNReal CompactlySupported

private abbrev I01 : Type := Set.Icc (0 : ℝ) 1
private abbrev CI : Type := C(I01, ℝ)
private abbrev H2 : Type := lp (fun _ : ℕ => ℝ) 2

private noncomputable def μ01 : Measure I01 := Measure.comap Subtype.val volume

private lemma map_μ01 : Measure.map Subtype.val μ01 = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have hemb : MeasurableEmbedding (Subtype.val : I01 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, μ01,
    Measure.comap_apply Subtype.val hemb.injective (fun t ht => hemb.measurableSet_image.mpr ht) _
      (hemb.measurable hs),
    Measure.restrict_apply hs]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc,
    Subtype.exists, exists_and_right, exists_eq_right]
  tauto

private lemma μ01_univ : μ01 Set.univ = 1 := by
  have h1 : Measure.map Subtype.val μ01 (Set.Icc (0 : ℝ) 1) = μ01 Set.univ := by
    rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc]
    congr 1
    ext x
    simp
  rw [← h1, map_μ01, Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
  norm_num

private instance instIsFiniteMeasureμ01 : IsFiniteMeasure μ01 :=
  ⟨by rw [μ01_univ]; exact ENNReal.one_lt_top⟩

private lemma measurePreserving_coe :
    MeasurePreserving (Subtype.val : I01 → ℝ) μ01 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨measurable_subtype_coe, map_μ01⟩

private lemma ae_restrict_Icc_of_ae_μ01 {p : ℝ → Prop}
    (h : ∀ᵐ x : I01 ∂μ01, p x.1) :
    ∀ᵐ y : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1), p y := by
  rw [ae_iff] at h ⊢
  let s : Set I01 := toMeasurable μ01 {x : I01 | ¬ p x.1}
  have hs_meas : MeasurableSet s := measurableSet_toMeasurable _ _
  have hs_zero : μ01 s = 0 := by rw [measure_toMeasurable]; exact h
  have hemb : MeasurableEmbedding (Subtype.val : I01 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hsub : {y : ℝ | ¬ p y} ⊆ (Subtype.val '' s) ∪ (Set.Icc (0 : ℝ) 1)ᶜ := by
    intro y hy
    by_cases hyI : y ∈ Set.Icc (0 : ℝ) 1
    · exact Or.inl ⟨⟨y, hyI⟩, subset_toMeasurable _ _ hy, rfl⟩
    · exact Or.inr hyI
  refine measure_mono_null hsub ?_
  refine measure_union_null ?_ (by rw [Measure.restrict_apply measurableSet_Icc.compl]; simp)
  rw [← map_μ01, Measure.map_apply hemb.measurable (hemb.measurableSet_image.mpr hs_meas),
    Set.preimage_image_eq s hemb.injective]
  exact hs_zero

private lemma norm_L1unit_eq_integral (f : L1unit) :
    ‖f‖ = ∫ x : I01, ‖f x.1‖ ∂μ01 := by
  rw [L1.norm_eq_integral_norm f]
  exact (measurePreserving_coe.integral_comp (MeasurableEmbedding.subtype_coe measurableSet_Icc)
    (fun x : ℝ => ‖f x‖)).symm

private lemma integrable_L1_mul_CI (f : L1unit) (g : CI) :
    Integrable (fun x : I01 => f x.1 * g x) μ01 := by
  have hf_int : Integrable (fun x : I01 => f x.1) μ01 :=
    (measurePreserving_coe.integrable_comp_emb
      (MeasurableEmbedding.subtype_coe measurableSet_Icc)).mpr (L1.integrable_coeFn f)
  have hbdd : ∀ x : I01, ‖g x‖ ≤ ‖g‖ := fun x => ContinuousMap.norm_coe_le_norm g x
  exact (hf_int.norm.mul_const ‖g‖).mono'
    (hf_int.aestronglyMeasurable.mul g.continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hbdd x) (abs_nonneg _))

private lemma embedL1Fun_bound (f : L1unit) (g : CI) :
    ‖∫ x : I01, f x.1 * g x ∂μ01‖ ≤ ‖f‖ * ‖g‖ := by
  calc ‖∫ x : I01, f x.1 * g x ∂μ01‖
      ≤ ∫ x : I01, ‖f x.1 * g x‖ ∂μ01 := norm_integral_le_integral_norm _
    _ ≤ ∫ x : I01, ‖f x.1‖ * ‖g‖ ∂μ01 := by
        have hf_int : Integrable (fun x : I01 => ‖f x.1‖) μ01 :=
          ((measurePreserving_coe.integrable_comp_emb
            (MeasurableEmbedding.subtype_coe measurableSet_Icc)).mpr
            (L1.integrable_coeFn f)).norm
        exact integral_mono (integrable_L1_mul_CI f g).norm (hf_int.mul_const ‖g‖) fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm g x) (norm_nonneg _)
    _ = (∫ x : I01, ‖f x.1‖ ∂μ01) * ‖g‖ := integral_mul_const _ _
    _ = ‖f‖ * ‖g‖ := by rw [← norm_L1unit_eq_integral f]

private noncomputable def embedL1Fun (f : L1unit) : CI →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ x : I01, f x.1 * g x ∂μ01
      map_add' := fun g₁ g₂ => by
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (integrable_L1_mul_CI f g₁) (integrable_L1_mul_CI f g₂)
      map_smul' := fun c g => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hrew : (fun x : I01 => f x.1 * (c * g x)) = fun x : I01 => c * (f x.1 * g x) := by
          funext x; ring
        rw [hrew, integral_const_mul] }
    ‖f‖
    (embedL1Fun_bound f)

private lemma norm_embedL1Fun_le (f : L1unit) : ‖embedL1Fun f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound (embedL1Fun f) (norm_nonneg f) (embedL1Fun_bound f)

private noncomputable def embedL1 : L1unit →L[ℝ] (CI →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := embedL1Fun
      map_add' := fun f₁ f₂ => by
        ext g
        change ∫ x : I01, (f₁ + f₂) x.1 * g x ∂μ01 =
          (∫ x : I01, f₁ x.1 * g x ∂μ01) + (∫ x : I01, f₂ x.1 * g x ∂μ01)
        have hae : (fun x : I01 => (f₁ + f₂) x.1 * g x) =ᵐ[μ01]
            fun x : I01 => f₁ x.1 * g x + f₂ x.1 * g x := by
          filter_upwards [measurePreserving_coe.quasiMeasurePreserving.ae (Lp.coeFn_add f₁ f₂)] with x hx
          simp only [Pi.add_apply] at hx
          rw [hx, add_mul]
        rw [integral_congr_ae hae]
        exact integral_add (integrable_L1_mul_CI f₁ g) (integrable_L1_mul_CI f₂ g)
      map_smul' := fun c f => by
        ext g
        change ∫ x : I01, (c • f) x.1 * g x ∂μ01 = c * ∫ x : I01, f x.1 * g x ∂μ01
        have hae : (fun x : I01 => (c • f) x.1 * g x) =ᵐ[μ01]
            fun x : I01 => c * (f x.1 * g x) := by
          filter_upwards [measurePreserving_coe.quasiMeasurePreserving.ae (Lp.coeFn_smul c f)] with x hx
          simp only [Pi.smul_apply, smul_eq_mul] at hx
          rw [hx, mul_assoc]
        rw [integral_congr_ae hae, integral_const_mul] }
    1
    (fun f => by rw [one_mul]; exact norm_embedL1Fun_le f)

private lemma norm_embedL1_le (f : L1unit) : ‖embedL1 f‖ ≤ ‖f‖ :=
  norm_embedL1Fun_le f

private noncomputable def posVal (Λ : CI →L[ℝ] ℝ) (f : CI) : ℝ :=
  sSup {r : ℝ | ∃ g : CI, 0 ≤ g ∧ g ≤ f ∧ Λ g = r}

private lemma posVal_bddAbove (Λ : CI →L[ℝ] ℝ) (f : CI) :
    BddAbove {r : ℝ | ∃ g : CI, 0 ≤ g ∧ g ≤ f ∧ Λ g = r} := by
  refine ⟨‖Λ‖ * ‖f‖, ?_⟩
  rintro r ⟨g, hg0, hgf, rfl⟩
  have hgn : ‖g‖ ≤ ‖f‖ := by
    rw [ContinuousMap.norm_le _ (norm_nonneg f)]
    intro x
    have h0 : 0 ≤ g x := hg0 x
    have hle : g x ≤ f x := hgf x
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact le_trans hle (le_trans (le_abs_self (f x)) (ContinuousMap.norm_coe_le_norm f x))
  calc Λ g ≤ |Λ g| := le_abs_self _
    _ = ‖Λ g‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖Λ‖ * ‖g‖ := Λ.le_opNorm g
    _ ≤ ‖Λ‖ * ‖f‖ := mul_le_mul_of_nonneg_left hgn (norm_nonneg Λ)

private lemma posVal_nonempty (Λ : CI →L[ℝ] ℝ) {f : CI} (hf : 0 ≤ f) :
    {r : ℝ | ∃ g : CI, 0 ≤ g ∧ g ≤ f ∧ Λ g = r}.Nonempty :=
  ⟨0, 0, le_rfl, hf, map_zero Λ⟩

private lemma le_posVal (Λ : CI →L[ℝ] ℝ) {f g : CI} (hg0 : 0 ≤ g) (hgf : g ≤ f) :
    Λ g ≤ posVal Λ f :=
  le_csSup (posVal_bddAbove Λ f) ⟨g, hg0, hgf, rfl⟩

private lemma posVal_nonneg (Λ : CI →L[ℝ] ℝ) {f : CI} (hf : 0 ≤ f) : 0 ≤ posVal Λ f := by
  simpa using le_posVal Λ (le_rfl : (0 : CI) ≤ 0) hf

private lemma posVal_add (Λ : CI →L[ℝ] ℝ) {f₁ f₂ : CI} (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) :
    posVal Λ (f₁ + f₂) = posVal Λ f₁ + posVal Λ f₂ := by
  apply le_antisymm
  · refine csSup_le (posVal_nonempty Λ (add_nonneg hf₁ hf₂)) ?_
    rintro r ⟨g, hg0, hgf, rfl⟩
    let g₁ : CI := g ⊓ f₁
    let g₂ : CI := g - g₁
    have hg₁0 : 0 ≤ g₁ := le_inf hg0 hf₁
    have hg₁le : g₁ ≤ f₁ := inf_le_right
    have hg₂0 : 0 ≤ g₂ := fun x => sub_nonneg.mpr (inf_le_left (a := g x) (b := f₁ x))
    have hg₂le : g₂ ≤ f₂ := fun x => by
      change g x - min (g x) (f₁ x) ≤ f₂ x
      have hsum : g x ≤ f₁ x + f₂ x := hgf x
      rcases le_total (g x) (f₁ x) with h | h
      · rw [min_eq_left h, sub_self]; exact hf₂ x
      · rw [min_eq_right h]; linarith
    have hsum_g : g = g₁ + g₂ := by ext x; simp [g₂]
    calc Λ g = Λ (g₁ + g₂) := by rw [hsum_g]
      _ = Λ g₁ + Λ g₂ := map_add Λ g₁ g₂
      _ ≤ posVal Λ f₁ + posVal Λ f₂ := add_le_add (le_posVal Λ hg₁0 hg₁le) (le_posVal Λ hg₂0 hg₂le)
  · have hle : ∀ r₁ ∈ {r : ℝ | ∃ g : CI, 0 ≤ g ∧ g ≤ f₁ ∧ Λ g = r},
        ∀ r₂ ∈ {r : ℝ | ∃ g : CI, 0 ≤ g ∧ g ≤ f₂ ∧ Λ g = r},
        r₁ + r₂ ≤ posVal Λ (f₁ + f₂) := by
      rintro _ ⟨g₁, hg₁0, hg₁f, rfl⟩ _ ⟨g₂, hg₂0, hg₂f, rfl⟩
      rw [← map_add Λ g₁ g₂]
      exact le_posVal Λ (add_nonneg hg₁0 hg₂0) (add_le_add hg₁f hg₂f)
    have h1 : ∀ r₁ ∈ {r : ℝ | ∃ g : CI, 0 ≤ g ∧ g ≤ f₁ ∧ Λ g = r},
        posVal Λ f₂ ≤ posVal Λ (f₁ + f₂) - r₁ := fun r₁ hr₁ =>
      csSup_le (posVal_nonempty Λ hf₂) fun r₂ hr₂ => by linarith [hle r₁ hr₁ r₂ hr₂]
    have h2 : posVal Λ f₁ ≤ posVal Λ (f₁ + f₂) - posVal Λ f₂ :=
      csSup_le (posVal_nonempty Λ hf₁) fun r₁ hr₁ => by linarith [h1 r₁ hr₁]
    linarith

private lemma posVal_smul (Λ : CI →L[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c) {f : CI} (hf : 0 ≤ f) :
    posVal Λ (c • f) = c * posVal Λ f := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp only [zero_smul, zero_mul]
    apply le_antisymm
    · refine csSup_le (posVal_nonempty Λ le_rfl) ?_
      rintro r ⟨g, hg0, hgf, rfl⟩
      have hg : g = 0 := le_antisymm hgf hg0
      rw [hg, map_zero]
    · exact posVal_nonneg Λ le_rfl
  · apply le_antisymm
    · refine csSup_le (posVal_nonempty Λ (smul_nonneg hc hf)) ?_
      rintro r ⟨g, hg0, hgf, rfl⟩
      have h1 : 0 ≤ c⁻¹ • g := smul_nonneg (inv_nonneg.mpr hc) hg0
      have h2 : c⁻¹ • g ≤ f := fun x => by
        have hx : g x ≤ c * f x := hgf x
        change c⁻¹ * g x ≤ f x
        rw [inv_mul_le_iff₀ hcpos]
        exact hx
      have hle := le_posVal Λ h1 h2
      rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hcpos] at hle
      exact hle
    · rw [← le_div_iff₀' hcpos]
      refine csSup_le (posVal_nonempty Λ hf) ?_
      rintro r ⟨g, hg0, hgf, rfl⟩
      rw [le_div_iff₀' hcpos]
      have hle := le_posVal Λ (smul_nonneg hc hg0) (smul_le_smul_of_nonneg_left hgf hc)
      rwa [map_smul, smul_eq_mul] at hle

private noncomputable def posPartFun (Λ : CI →L[ℝ] ℝ) (f : CI) : ℝ :=
  posVal Λ (f ⊔ 0) - posVal Λ ((-f) ⊔ 0)

private lemma posPartFun_of_nonneg (Λ : CI →L[ℝ] ℝ) {f : CI} (hf : 0 ≤ f) :
    posPartFun Λ f = posVal Λ f := by
  have h1 : f ⊔ 0 = f := sup_eq_left.mpr hf
  have h2 : (-f) ⊔ 0 = 0 := sup_eq_right.mpr (neg_nonpos.mpr hf)
  have h0 : posVal Λ 0 = 0 := by
    have := posVal_smul Λ (le_refl (0 : ℝ)) (le_refl (0 : CI))
    simpa using this
  simp [posPartFun, h1, h2, h0]

private lemma posPartFun_eq_sub (Λ : CI →L[ℝ] ℝ) {f a b : CI} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : f = a - b) : posPartFun Λ f = posVal Λ a - posVal Λ b := by
  have hfp : f ⊔ 0 - (-f) ⊔ 0 = f := by
    ext x
    change max (f x) 0 - max (-f x) 0 = f x
    rcases le_total (f x) 0 with hx | hx
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
  have heq : (f ⊔ 0) + b = a + ((-f) ⊔ 0) := by
    ext x
    have h1 := congrArg (fun u : CI => u x) hfp
    have h2 := congrArg (fun u : CI => u x) h
    change max (f x) 0 - max (-f x) 0 = f x at h1
    change f x = a x - b x at h2
    change max (f x) 0 + b x = a x + max (-f x) 0
    linarith
  have hval := congrArg (posVal Λ) heq
  rw [posVal_add Λ le_sup_right hb, posVal_add Λ ha le_sup_right] at hval
  unfold posPartFun
  linarith

private noncomputable def posPartPLM (Λ : CI →L[ℝ] ℝ) : C_c(I01, ℝ) →ₚ[ℝ] ℝ :=
  { toFun := fun f => posPartFun Λ f.toContinuousMap
    map_add' := fun f g => by
      let fp := f.toContinuousMap ⊔ 0
      let fn := (-f.toContinuousMap) ⊔ 0
      let gp := g.toContinuousMap ⊔ 0
      let gn := (-g.toContinuousMap) ⊔ 0
      have hdecomp : (f + g).toContinuousMap = (fp + gp) - (fn + gn) := by
        ext x
        change f x + g x = (max (f x) 0 + max (g x) 0) - (max (-f x) 0 + max (-g x) 0)
        rcases le_total (f x) 0 with hf | hf <;> rcases le_total (g x) 0 with hg | hg
        · rw [max_eq_right hf, max_eq_right hg, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_right hf, max_eq_left hg, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · rw [max_eq_left hf, max_eq_right hg, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left hf, max_eq_left hg, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
      rw [posPartFun_eq_sub Λ (add_nonneg le_sup_right le_sup_right)
        (add_nonneg le_sup_right le_sup_right) hdecomp,
        posVal_add Λ le_sup_right le_sup_right, posVal_add Λ le_sup_right le_sup_right]
      unfold posPartFun
      ring
    map_smul' := fun c f => by
      simp only [RingHom.id_apply, smul_eq_mul]
      rcases le_total 0 c with hc | hc
      · have hdecomp : (c • f).toContinuousMap =
            c • (f.toContinuousMap ⊔ 0) - c • ((-f.toContinuousMap) ⊔ 0) := by
          ext x
          change c * f x = c * max (f x) 0 - c * max (-f x) 0
          rcases le_total (f x) 0 with hf | hf
          · rw [max_eq_right hf, max_eq_left (by linarith)]; ring
          · rw [max_eq_left hf, max_eq_right (by linarith)]; ring
        rw [posPartFun_eq_sub Λ (smul_nonneg hc le_sup_right) (smul_nonneg hc le_sup_right) hdecomp,
          posVal_smul Λ hc le_sup_right, posVal_smul Λ hc le_sup_right]
        unfold posPartFun
        ring
      · have hc' : 0 ≤ -c := neg_nonneg.mpr hc
        have hdecomp : (c • f).toContinuousMap =
            (-c) • ((-f.toContinuousMap) ⊔ 0) - (-c) • (f.toContinuousMap ⊔ 0) := by
          ext x
          change c * f x = (-c) * max (-f x) 0 - (-c) * max (f x) 0
          rcases le_total (f x) 0 with hf | hf
          · rw [max_eq_right hf, max_eq_left (by linarith)]; ring
          · rw [max_eq_left hf, max_eq_right (by linarith)]; ring
        rw [posPartFun_eq_sub Λ (smul_nonneg hc' le_sup_right) (smul_nonneg hc' le_sup_right) hdecomp,
          posVal_smul Λ hc' le_sup_right, posVal_smul Λ hc' le_sup_right]
        unfold posPartFun
        ring
    monotone' := fun f g hfg => by
      have hsub : 0 ≤ g.toContinuousMap - f.toContinuousMap := sub_nonneg.mpr hfg
      have hge : 0 ≤ posVal Λ (g.toContinuousMap - f.toContinuousMap) := posVal_nonneg Λ hsub
      have hdiff : posPartFun Λ g.toContinuousMap - posPartFun Λ f.toContinuousMap =
          posVal Λ (g.toContinuousMap - f.toContinuousMap) := by
        have hg_eq : g.toContinuousMap =
            (f.toContinuousMap ⊔ 0 + (g.toContinuousMap - f.toContinuousMap)) -
            ((-f.toContinuousMap) ⊔ 0) := by
          ext x
          change g x = (max (f x) 0 + (g x - f x)) - max (-f x) 0
          rcases le_total (f x) 0 with hf | hf
          · rw [max_eq_right hf, max_eq_left (by linarith)]; ring
          · rw [max_eq_left hf, max_eq_right (by linarith)]; ring
        rw [posPartFun_eq_sub Λ (add_nonneg le_sup_right hsub) le_sup_right hg_eq,
          posVal_add Λ le_sup_right hsub]
        unfold posPartFun
        ring
      linarith }

private noncomputable def negPartPLM (Λ : CI →L[ℝ] ℝ) : C_c(I01, ℝ) →ₚ[ℝ] ℝ :=
  { toFun := fun f => posPartPLM Λ f - Λ f.toContinuousMap
    map_add' := fun f g => by
      have h1 := map_add (posPartPLM Λ) f g
      have h2 := map_add Λ f.toContinuousMap g.toContinuousMap
      change posPartPLM Λ (f + g) - Λ (f.toContinuousMap + g.toContinuousMap) = _
      linarith
    map_smul' := fun c f => by
      simp only [RingHom.id_apply, smul_eq_mul]
      have h1 := map_smul (posPartPLM Λ) c f
      have h2 := map_smul Λ c f.toContinuousMap
      simp only [smul_eq_mul] at h1 h2
      change posPartPLM Λ (c • f) - Λ (c • f.toContinuousMap) = _
      linarith
    monotone' := fun f g hfg => by
      have hsub : 0 ≤ g.toContinuousMap - f.toContinuousMap := sub_nonneg.mpr hfg
      have hle : Λ (g.toContinuousMap - f.toContinuousMap) ≤
          posVal Λ (g.toContinuousMap - f.toContinuousMap) :=
        le_posVal Λ hsub le_rfl
      have hsub_cc : posPartPLM Λ g - posPartPLM Λ f =
          posVal Λ (g.toContinuousMap - f.toContinuousMap) := by
        have h := map_sub (posPartPLM Λ) g f
        rw [← h]
        exact posPartFun_of_nonneg Λ hsub
      have hΛ : Λ g.toContinuousMap - Λ f.toContinuousMap =
          Λ (g.toContinuousMap - f.toContinuousMap) := (map_sub Λ _ _).symm
      linarith }

private noncomputable def oneCc : C_c(I01, ℝ) :=
  ⟨ContinuousMap.const I01 (1 : ℝ), HasCompactSupport.of_compactSpace _⟩

private lemma posPart_add_negPart_one_le (Λ : CI →L[ℝ] ℝ) :
    posPartPLM Λ oneCc + negPartPLM Λ oneCc ≤ ‖Λ‖ := by
  have h1 : posPartPLM Λ oneCc = posVal Λ (1 : CI) :=
    posPartFun_of_nonneg Λ (fun _ => zero_le_one)
  have h2 : negPartPLM Λ oneCc = posVal Λ (1 : CI) - Λ (1 : CI) := by
    change posPartPLM Λ oneCc - Λ (1 : CI) = _
    rw [h1]
  rw [h1, h2]
  have hgoal : posVal Λ (1 : CI) ≤ (‖Λ‖ + Λ (1 : CI)) / 2 := by
    refine csSup_le (posVal_nonempty Λ (fun _ => zero_le_one)) ?_
    rintro r ⟨g, hg0, hg1, rfl⟩
    let h : CI := (2 : ℝ) • g - (1 : CI)
    have hh_norm : ‖h‖ ≤ 1 := by
      rw [ContinuousMap.norm_le _ zero_le_one]
      intro x
      have hx0 : 0 ≤ g x := hg0 x
      have hx1 : g x ≤ 1 := hg1 x
      change |2 * g x - 1| ≤ 1
      rw [abs_le]
      constructor <;> linarith
    have hΛh : Λ h ≤ ‖Λ‖ := by
      calc Λ h ≤ ‖Λ h‖ := le_abs_self _
        _ ≤ ‖Λ‖ * ‖h‖ := Λ.le_opNorm h
        _ ≤ ‖Λ‖ * 1 := mul_le_mul_of_nonneg_left hh_norm (norm_nonneg Λ)
        _ = ‖Λ‖ := mul_one _
    have hΛeq : Λ h = 2 * Λ g - Λ (1 : CI) := by
      dsimp only [h]
      rw [map_sub, map_smul, smul_eq_mul]
    linarith
  linarith

private noncomputable abbrev μPos (Λ : CI →L[ℝ] ℝ) : Measure I01 :=
  RealRMK.rieszMeasure (posPartPLM Λ)

private noncomputable abbrev μNeg (Λ : CI →L[ℝ] ℝ) : Measure I01 :=
  RealRMK.rieszMeasure (negPartPLM Λ)

private instance instIsFiniteMeasureμPos (Λ : CI →L[ℝ] ℝ) : IsFiniteMeasure (μPos Λ) :=
  ⟨isCompact_univ.measure_lt_top⟩

private instance instIsFiniteMeasureμNeg (Λ : CI →L[ℝ] ℝ) : IsFiniteMeasure (μNeg Λ) :=
  ⟨isCompact_univ.measure_lt_top⟩

private lemma μPos_univ_toReal (Λ : CI →L[ℝ] ℝ) :
    (μPos Λ Set.univ).toReal = posPartPLM Λ oneCc := by
  have h := RealRMK.integral_rieszMeasure (posPartPLM Λ) oneCc
  simpa [μPos, oneCc, measureReal_def] using h

private lemma μNeg_univ_toReal (Λ : CI →L[ℝ] ℝ) :
    (μNeg Λ Set.univ).toReal = negPartPLM Λ oneCc := by
  have h := RealRMK.integral_rieszMeasure (negPartPLM Λ) oneCc
  simpa [μNeg, oneCc, measureReal_def] using h

private noncomputable def rnFun (Λ : CI →L[ℝ] ℝ) (x : ℝ) : ℝ :=
  if h : x ∈ Set.Icc (0 : ℝ) 1 then
    ((μPos Λ).rnDeriv μ01 ⟨x, h⟩).toReal - ((μNeg Λ).rnDeriv μ01 ⟨x, h⟩).toReal
  else 0

private lemma integrable_rnDeriv_toReal (μ : Measure I01) [IsFiniteMeasure μ] :
    Integrable (fun x : I01 => (μ.rnDeriv μ01 x).toReal) μ01 := by
  refine ⟨(μ.measurable_rnDeriv μ01).ennreal_toReal.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ x : I01, ‖(μ.rnDeriv μ01 x).toReal‖ₑ ∂μ01
      ≤ ∫⁻ x : I01, μ.rnDeriv μ01 x ∂μ01 := by
        refine lintegral_mono fun x => ?_
        rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
    _ < ⊤ := Measure.lintegral_rnDeriv_lt_top μ μ01

private lemma integral_rnDeriv_toReal_le (μ : Measure I01) [IsFiniteMeasure μ] :
    ∫ x : I01, (μ.rnDeriv μ01 x).toReal ∂μ01 ≤ (μ Set.univ).toReal := by
  have h1 : ∫⁻ x : I01, ENNReal.ofReal ((μ.rnDeriv μ01 x).toReal) ∂μ01 ≤ μ Set.univ := by
    calc ∫⁻ x : I01, ENNReal.ofReal ((μ.rnDeriv μ01 x).toReal) ∂μ01
        ≤ ∫⁻ x : I01, μ.rnDeriv μ01 x ∂μ01 := lintegral_mono fun _ => ENNReal.ofReal_toReal_le
      _ ≤ μ Set.univ := Measure.lintegral_rnDeriv_le
  have h2 : ENNReal.ofReal (∫ x : I01, (μ.rnDeriv μ01 x).toReal ∂μ01) =
      ∫⁻ x : I01, ENNReal.ofReal ((μ.rnDeriv μ01 x).toReal) ∂μ01 := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_rnDeriv_toReal μ)
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
  rw [← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ Set.univ), h2]
  exact h1

private lemma memLp_rnFun (Λ : CI →L[ℝ] ℝ) :
    MemLp (rnFun Λ) 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [memLp_one_iff_integrable]
  have hint : Integrable (fun x : I01 => rnFun Λ x.1) μ01 := by
    have heq : (fun x : I01 => rnFun Λ x.1) =
        fun x : I01 => ((μPos Λ).rnDeriv μ01 x).toReal - ((μNeg Λ).rnDeriv μ01 x).toReal := by
      funext x; simp [rnFun, x.2]
    rw [heq]
    exact (integrable_rnDeriv_toReal (μPos Λ)).sub (integrable_rnDeriv_toReal (μNeg Λ))
  exact (measurePreserving_coe.integrable_comp_emb
    (MeasurableEmbedding.subtype_coe measurableSet_Icc)).mp hint

private noncomputable def projL1Fun (Λ : CI →L[ℝ] ℝ) : L1unit :=
  (memLp_rnFun Λ).toLp (rnFun Λ)

private lemma norm_projL1Fun_le (Λ : CI →L[ℝ] ℝ) : ‖projL1Fun Λ‖ ≤ ‖Λ‖ := by
  rw [norm_L1unit_eq_integral]
  have hae : (fun x : I01 => ‖(projL1Fun Λ) x.1‖) =ᵐ[μ01] fun x : I01 => |rnFun Λ x.1| := by
    filter_upwards [measurePreserving_coe.quasiMeasurePreserving.ae
      ((memLp_rnFun Λ).coeFn_toLp)] with x hx
    change ‖(MemLp.toLp (rnFun Λ) (memLp_rnFun Λ)) x.1‖ = |rnFun Λ x.1|
    rw [hx, Real.norm_eq_abs]
  rw [integral_congr_ae hae]
  have hle : ∫ x : I01, |rnFun Λ x.1| ∂μ01 ≤
      ∫ x : I01, (((μPos Λ).rnDeriv μ01 x).toReal + ((μNeg Λ).rnDeriv μ01 x).toReal) ∂μ01 := by
    refine integral_mono ?_ ((integrable_rnDeriv_toReal (μPos Λ)).add
      (integrable_rnDeriv_toReal (μNeg Λ))) fun x => ?_
    · exact ((measurePreserving_coe.integrable_comp_emb
        (MeasurableEmbedding.subtype_coe measurableSet_Icc)).mpr
        ((memLp_one_iff_integrable).mp (memLp_rnFun Λ))).abs
    · simp only [rnFun, x.2, dite_true]
      calc |((μPos Λ).rnDeriv μ01 x).toReal - ((μNeg Λ).rnDeriv μ01 x).toReal|
          ≤ |((μPos Λ).rnDeriv μ01 x).toReal| + |((μNeg Λ).rnDeriv μ01 x).toReal| :=
            abs_sub _ _
        _ = ((μPos Λ).rnDeriv μ01 x).toReal + ((μNeg Λ).rnDeriv μ01 x).toReal := by
            rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
  calc ∫ x : I01, |rnFun Λ x.1| ∂μ01
      ≤ (∫ x : I01, ((μPos Λ).rnDeriv μ01 x).toReal ∂μ01) +
        (∫ x : I01, ((μNeg Λ).rnDeriv μ01 x).toReal ∂μ01) := by
          rw [← integral_add (integrable_rnDeriv_toReal (μPos Λ))
            (integrable_rnDeriv_toReal (μNeg Λ))]
          exact hle
    _ ≤ (μPos Λ Set.univ).toReal + (μNeg Λ Set.univ).toReal :=
        add_le_add (integral_rnDeriv_toReal_le (μPos Λ)) (integral_rnDeriv_toReal_le (μNeg Λ))
    _ = posPartPLM Λ oneCc + negPartPLM Λ oneCc := by
        rw [μPos_univ_toReal, μNeg_univ_toReal]
    _ ≤ ‖Λ‖ := posPart_add_negPart_one_le Λ

private lemma rnDeriv_eq_of_measure_add_eq {μ₁ μ₂ ν₁ ν₂ : Measure I01}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : μ₁ + ν₂ = μ₂ + ν₁) :
    (fun x : I01 => (μ₁.rnDeriv μ01 x).toReal - (ν₁.rnDeriv μ01 x).toReal) =ᵐ[μ01]
    (fun x : I01 => (μ₂.rnDeriv μ01 x).toReal - (ν₂.rnDeriv μ01 x).toReal) := by
  have h1 := Measure.rnDeriv_add' μ₁ ν₂ μ01
  have h2 := Measure.rnDeriv_add' μ₂ ν₁ μ01
  have hlt1 := Measure.rnDeriv_lt_top μ₁ μ01
  have hlt2 := Measure.rnDeriv_lt_top μ₂ μ01
  have hlt3 := Measure.rnDeriv_lt_top ν₁ μ01
  have hlt4 := Measure.rnDeriv_lt_top ν₂ μ01
  filter_upwards [h1, h2, hlt1, hlt2, hlt3, hlt4] with x hx1 hx2 h1t h2t h3t h4t
  have heq : μ₁.rnDeriv μ01 x + ν₂.rnDeriv μ01 x = μ₂.rnDeriv μ01 x + ν₁.rnDeriv μ01 x := by
    calc μ₁.rnDeriv μ01 x + ν₂.rnDeriv μ01 x
        = (μ₁ + ν₂).rnDeriv μ01 x := hx1.symm
      _ = (μ₂ + ν₁).rnDeriv μ01 x := by rw [h]
      _ = μ₂.rnDeriv μ01 x + ν₁.rnDeriv μ01 x := hx2
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add h1t.ne h4t.ne, ENNReal.toReal_add h2t.ne h3t.ne] at hreal
  linarith

private lemma integral_μPos_sub_μNeg (Λ : CI →L[ℝ] ℝ) (g : C_c(I01, ℝ)) :
    (∫ x : I01, g x ∂μPos Λ) - (∫ x : I01, g x ∂μNeg Λ) = Λ g.toContinuousMap := by
  rw [μPos, μNeg, RealRMK.integral_rieszMeasure, RealRMK.integral_rieszMeasure]
  change posPartPLM Λ g - (posPartPLM Λ g - Λ g.toContinuousMap) = Λ g.toContinuousMap
  ring

private lemma projL1Fun_add (Λ₁ Λ₂ : CI →L[ℝ] ℝ) :
    projL1Fun (Λ₁ + Λ₂) = projL1Fun Λ₁ + projL1Fun Λ₂ := by
  have hmeas : μPos (Λ₁ + Λ₂) + (μNeg Λ₁ + μNeg Λ₂) = μNeg (Λ₁ + Λ₂) + (μPos Λ₁ + μPos Λ₂) := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g => ?_
    have hint : ∀ (μ : Measure I01), IsFiniteMeasure μ → Integrable (fun x => g x) μ :=
      fun μ hμ => by
        have := hμ
        exact g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add_measure (hint _ inferInstance) (hint _ inferInstance),
      integral_add_measure (hint _ inferInstance) (hint _ inferInstance),
      integral_add_measure (hint _ inferInstance) (hint _ inferInstance),
      integral_add_measure (hint _ inferInstance) (hint _ inferInstance)]
    have h0 := integral_μPos_sub_μNeg (Λ₁ + Λ₂) g
    have h1 := integral_μPos_sub_μNeg Λ₁ g
    have h2 := integral_μPos_sub_μNeg Λ₂ g
    simp only [ContinuousLinearMap.add_apply] at h0
    linarith
  have hae_sub := rnDeriv_eq_of_measure_add_eq hmeas
  have hadd1 := Measure.rnDeriv_add (μPos Λ₁) (μPos Λ₂) μ01
  have hadd2 := Measure.rnDeriv_add (μNeg Λ₁) (μNeg Λ₂) μ01
  have hae_I01 : (fun x : I01 => rnFun (Λ₁ + Λ₂) x.1) =ᵐ[μ01]
      fun x : I01 => rnFun Λ₁ x.1 + rnFun Λ₂ x.1 := by
    filter_upwards [hae_sub, hadd1, hadd2,
      Measure.rnDeriv_lt_top (μPos Λ₁) μ01, Measure.rnDeriv_lt_top (μPos Λ₂) μ01,
      Measure.rnDeriv_lt_top (μNeg Λ₁) μ01, Measure.rnDeriv_lt_top (μNeg Λ₂) μ01] with x hx ha1 ha2 ht1 ht2 ht3 ht4
    simp only [rnFun, x.2, dite_true]
    have h1 : ((μPos Λ₁ + μPos Λ₂).rnDeriv μ01 x).toReal =
        ((μPos Λ₁).rnDeriv μ01 x).toReal + ((μPos Λ₂).rnDeriv μ01 x).toReal := by
      rw [ha1, Pi.add_apply, ENNReal.toReal_add ht1.ne ht2.ne]
    have h2 : ((μNeg Λ₁ + μNeg Λ₂).rnDeriv μ01 x).toReal =
        ((μNeg Λ₁).rnDeriv μ01 x).toReal + ((μNeg Λ₂).rnDeriv μ01 x).toReal := by
      rw [ha2, Pi.add_apply, ENNReal.toReal_add ht3.ne ht4.ne]
    linarith
  have hae_R : rnFun (Λ₁ + Λ₂) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun x => rnFun Λ₁ x + rnFun Λ₂ x :=
    ae_restrict_Icc_of_ae_μ01 hae_I01
  apply Lp.ext
  filter_upwards [(memLp_rnFun (Λ₁ + Λ₂)).coeFn_toLp, Lp.coeFn_add (projL1Fun Λ₁) (projL1Fun Λ₂),
    (memLp_rnFun Λ₁).coeFn_toLp, (memLp_rnFun Λ₂).coeFn_toLp, hae_R] with x h0 hadd h1 h2 hR
  simp only [Pi.add_apply] at hadd
  rw [hadd]
  change (MemLp.toLp (rnFun (Λ₁ + Λ₂)) _) x =
    (MemLp.toLp (rnFun Λ₁) _) x + (MemLp.toLp (rnFun Λ₂) _) x
  rw [h0, h1, h2, hR]

private lemma projL1Fun_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (Λ : CI →L[ℝ] ℝ) :
    projL1Fun (c • Λ) = c • projL1Fun Λ := by
  let r : ℝ≥0 := ⟨c, hc⟩
  have hmeas : μPos (c • Λ) + r • μNeg Λ = μNeg (c • Λ) + r • μPos Λ := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g => ?_
    have hint : ∀ (μ : Measure I01), IsFiniteMeasure μ → Integrable (fun x => g x) μ :=
      fun μ hμ => by
        have := hμ
        exact g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add_measure (hint _ inferInstance) (hint _ inferInstance),
      integral_add_measure (hint _ inferInstance) (hint _ inferInstance),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul]
    have h0 := integral_μPos_sub_μNeg (c • Λ) g
    have h1 := integral_μPos_sub_μNeg Λ g
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul] at h0
    have hr : (r : ℝ) = c := rfl
    rw [hr]
    nlinarith
  have hae_sub := rnDeriv_eq_of_measure_add_eq hmeas
  have hsmul1 := Measure.rnDeriv_smul_left (μPos Λ) μ01 r
  have hsmul2 := Measure.rnDeriv_smul_left (μNeg Λ) μ01 r
  have hae_I01 : (fun x : I01 => rnFun (c • Λ) x.1) =ᵐ[μ01]
      fun x : I01 => c * rnFun Λ x.1 := by
    filter_upwards [hae_sub, hsmul1, hsmul2] with x hx hs1 hs2
    simp only [rnFun, x.2, dite_true]
    have h1 : ((r • μPos Λ).rnDeriv μ01 x).toReal = c * ((μPos Λ).rnDeriv μ01 x).toReal := by
      rw [hs1, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.coe_toReal]
      rfl
    have h2 : ((r • μNeg Λ).rnDeriv μ01 x).toReal = c * ((μNeg Λ).rnDeriv μ01 x).toReal := by
      rw [hs2, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.coe_toReal]
      rfl
    linarith
  have hae_R : rnFun (c • Λ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun x => c * rnFun Λ x :=
    ae_restrict_Icc_of_ae_μ01 hae_I01
  apply Lp.ext
  filter_upwards [(memLp_rnFun (c • Λ)).coeFn_toLp, Lp.coeFn_smul c (projL1Fun Λ),
    (memLp_rnFun Λ).coeFn_toLp, hae_R] with x h0 hsm h1 hR
  simp only [Pi.smul_apply, smul_eq_mul] at hsm
  rw [hsm]
  change (MemLp.toLp (rnFun (c • Λ)) _) x = c * (MemLp.toLp (rnFun Λ) _) x
  rw [h0, h1, hR]

private lemma projL1Fun_zero : projL1Fun 0 = 0 := by
  have h := projL1Fun_smul_nonneg (le_refl (0 : ℝ)) 0
  simpa using h

private lemma projL1Fun_neg (Λ : CI →L[ℝ] ℝ) : projL1Fun (-Λ) = -projL1Fun Λ := by
  have h := projL1Fun_add Λ (-Λ)
  rw [add_neg_cancel, projL1Fun_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma projL1Fun_smul (c : ℝ) (Λ : CI →L[ℝ] ℝ) : projL1Fun (c • Λ) = c • projL1Fun Λ := by
  rcases le_total 0 c with hc | hc
  · exact projL1Fun_smul_nonneg hc Λ
  · have hc' : 0 ≤ -c := neg_nonneg.mpr hc
    have h1 : c • Λ = -((-c) • Λ) := by ext f; simp
    have h2 : -((-c) • projL1Fun Λ) = c • projL1Fun Λ := by rw [neg_smul, neg_neg]
    rw [h1, projL1Fun_neg, projL1Fun_smul_nonneg hc', h2]

private lemma projL1Fun_embedL1 (f : L1unit) : projL1Fun (embedL1 f) = f := by
  let g : ℝ → ℝ := (Lp.aestronglyMeasurable f).mk f
  have hg_meas : Measurable g := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hfg_ae : f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g :=
    (Lp.aestronglyMeasurable f).ae_eq_mk
  let gp : I01 → ℝ≥0∞ := fun x => ENNReal.ofReal (max (g x.1) 0)
  let gn : I01 → ℝ≥0∞ := fun x => ENNReal.ofReal (max (-g x.1) 0)
  have hgp_meas : Measurable gp :=
    ((hg_meas.comp measurable_subtype_coe).max measurable_const).ennreal_ofReal
  have hgn_meas : Measurable gn :=
    (((hg_meas.comp measurable_subtype_coe).neg).max measurable_const).ennreal_ofReal
  let νp : Measure I01 := μ01.withDensity gp
  let νn : Measure I01 := μ01.withDensity gn
  have hg_int : Integrable (fun x : I01 => g x.1) μ01 := by
    have hf_int : Integrable (fun x : I01 => f x.1) μ01 :=
      (measurePreserving_coe.integrable_comp_emb
        (MeasurableEmbedding.subtype_coe measurableSet_Icc)).mpr (L1.integrable_coeFn f)
    exact hf_int.congr (measurePreserving_coe.quasiMeasurePreserving.ae hfg_ae)
  have hνp_fin : IsFiniteMeasure νp := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ x : I01, gp x ∂μ01
        ≤ ∫⁻ x : I01, ‖g x.1‖ₑ ∂μ01 := by
          refine lintegral_mono fun x => ?_
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))
      _ < ⊤ := hg_int.2
  have hνn_fin : IsFiniteMeasure νn := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ x : I01, gn x ∂μ01
        ≤ ∫⁻ x : I01, ‖g x.1‖ₑ ∂μ01 := by
          refine lintegral_mono fun x => ?_
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (max_le (neg_le_abs _) (abs_nonneg _))
      _ < ⊤ := hg_int.2
  have hmeas : μPos (embedL1 f) + νn = μNeg (embedL1 f) + νp := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun h => ?_
    have hint : ∀ (μ : Measure I01), IsFiniteMeasure μ → Integrable (fun x => h x) μ :=
      fun μ hμ => by
        have := hμ
        exact h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add_measure (hint _ inferInstance) (hint _ inferInstance),
      integral_add_measure (hint _ inferInstance) (hint _ inferInstance)]
    have hνp_int : ∫ x : I01, h x ∂νp = ∫ x : I01, max (g x.1) 0 * h x ∂μ01 := by
      rw [integral_withDensity_eq_integral_toReal_smul hgp_meas
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext x
      rw [smul_eq_mul, ENNReal.toReal_ofReal (le_max_right _ _)]
    have hνn_int : ∫ x : I01, h x ∂νn = ∫ x : I01, max (-g x.1) 0 * h x ∂μ01 := by
      rw [integral_withDensity_eq_integral_toReal_smul hgn_meas
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext x
      rw [smul_eq_mul, ENNReal.toReal_ofReal (le_max_right _ _)]
    have hpos_int : Integrable (fun x : I01 => max (g x.1) 0 * h x) μ01 := by
      refine (hg_int.norm.mul_const ‖h.toContinuousMap‖).mono'
        (((hg_meas.comp measurable_subtype_coe).max measurable_const).aestronglyMeasurable.mul
          h.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _)]
      exact mul_le_mul (max_le (le_abs_self _) (abs_nonneg _))
        (ContinuousMap.norm_coe_le_norm h.toContinuousMap x) (abs_nonneg _) (abs_nonneg _)
    have hneg_int : Integrable (fun x : I01 => max (-g x.1) 0 * h x) μ01 := by
      refine (hg_int.norm.mul_const ‖h.toContinuousMap‖).mono'
        ((((hg_meas.comp measurable_subtype_coe).neg).max measurable_const).aestronglyMeasurable.mul
          h.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _)]
      exact mul_le_mul (max_le (neg_le_abs _) (abs_nonneg _))
        (ContinuousMap.norm_coe_le_norm h.toContinuousMap x) (abs_nonneg _) (abs_nonneg _)
    have hsub_ν : (∫ x : I01, h x ∂νp) - (∫ x : I01, h x ∂νn) =
        embedL1 f h.toContinuousMap := by
      rw [hνp_int, hνn_int, ← integral_sub hpos_int hneg_int]
      have hae_g : (fun x : I01 => max (g x.1) 0 * h x - max (-g x.1) 0 * h x) =ᵐ[μ01]
          fun x : I01 => f x.1 * h x := by
        filter_upwards [measurePreserving_coe.quasiMeasurePreserving.ae hfg_ae] with x hx
        rw [hx]
        rcases le_total (g x.1) 0 with hle | hle
        · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
        · rw [max_eq_left hle, max_eq_right (by linarith)]; ring
      exact integral_congr_ae hae_g
    have hsub_μ := integral_μPos_sub_μNeg (embedL1 f) h
    linarith
  have hae_sub := rnDeriv_eq_of_measure_add_eq hmeas
  have hrp := Measure.rnDeriv_withDensity μ01 hgp_meas
  have hrn := Measure.rnDeriv_withDensity μ01 hgn_meas
  have hae_I01 : (fun x : I01 => rnFun (embedL1 f) x.1) =ᵐ[μ01] fun x : I01 => g x.1 := by
    filter_upwards [hae_sub, hrp, hrn] with x hx hp hn
    simp only [rnFun, x.2, dite_true]
    have hp' : (νp.rnDeriv μ01 x).toReal = max (g x.1) 0 := by
      rw [hp]; exact ENNReal.toReal_ofReal (le_max_right _ _)
    have hn' : (νn.rnDeriv μ01 x).toReal = max (-g x.1) 0 := by
      rw [hn]; exact ENNReal.toReal_ofReal (le_max_right _ _)
    have hsub : ((μPos (embedL1 f)).rnDeriv μ01 x).toReal -
        ((μNeg (embedL1 f)).rnDeriv μ01 x).toReal = max (g x.1) 0 - max (-g x.1) 0 := by
      linarith
    rw [hsub]
    rcases le_total (g x.1) 0 with hle | hle
    · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hle, max_eq_right (by linarith)]; ring
  have hae_R : rnFun (embedL1 f) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g :=
    ae_restrict_Icc_of_ae_μ01 hae_I01
  apply Lp.ext
  filter_upwards [(memLp_rnFun (embedL1 f)).coeFn_toLp, hae_R, hfg_ae] with x h1 h2 h3
  change (MemLp.toLp (rnFun (embedL1 f)) _) x = f x
  rw [h1, h2, ← h3]

private lemma norm_embedL1 (f : L1unit) : ‖embedL1 f‖ = ‖f‖ := by
  apply le_antisymm (norm_embedL1_le f)
  calc ‖f‖ = ‖projL1Fun (embedL1 f)‖ := by rw [projL1Fun_embedL1]
    _ ≤ ‖embedL1 f‖ := norm_projL1Fun_le (embedL1 f)

/-! ### Section 2: Strictly convex dual renormings of `C([0,1])` -/

private def monoCI (k : ℕ) : CI :=
  ⟨fun t => t.1 ^ k, (continuous_subtype_val).pow k⟩

private lemma norm_monoCI_le (k : ℕ) : ‖monoCI k‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro t
  change |t.1 ^ k| ≤ 1
  rw [abs_of_nonneg (pow_nonneg t.2.1 k)]
  exact pow_le_one₀ t.2.1 t.2.2

private noncomputable def δSeq (n : ℕ) : ℝ := 1 / (2 * ((n : ℝ) + 1))

private lemma δSeq_pos (n : ℕ) : 0 < δSeq n := by
  unfold δSeq; positivity

private lemma norm_A_term_le (n : ℕ) (c : H2) (k : ℕ) :
    ‖(δSeq n * (1 / 2 : ℝ) ^ k * c k) • monoCI k‖ ≤ (δSeq n * ‖c‖) * (1 / 2 : ℝ) ^ k := by
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (δSeq_pos n),
    abs_of_nonneg (pow_nonneg (by norm_num) k)]
  have hck : |c k| ≤ ‖c‖ := by
    have := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) c k
    simpa [Real.norm_eq_abs] using this
  have h1 : 0 ≤ δSeq n * (1 / 2 : ℝ) ^ k := mul_nonneg (δSeq_pos n).le (pow_nonneg (by norm_num) k)
  calc δSeq n * (1 / 2 : ℝ) ^ k * |c k| * ‖monoCI k‖
      ≤ δSeq n * (1 / 2 : ℝ) ^ k * ‖c‖ * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hck h1)
          (norm_monoCI_le k) (norm_nonneg _) (mul_nonneg h1 (norm_nonneg c))
    _ = δSeq n * ‖c‖ * (1 / 2 : ℝ) ^ k := by ring

private lemma summable_norm_A_term (n : ℕ) (c : H2) :
    Summable (fun k : ℕ => ‖(δSeq n * (1 / 2 : ℝ) ^ k * c k) • monoCI k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_A_term_le n c)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

private lemma summable_A_term (n : ℕ) (c : H2) :
    Summable (fun k : ℕ => (δSeq n * (1 / 2 : ℝ) ^ k * c k) • monoCI k) :=
  (summable_norm_A_term n c).of_norm

private lemma mapA_bound (n : ℕ) (c : H2) :
    ‖∑' k : ℕ, (δSeq n * (1 / 2 : ℝ) ^ k * c k) • monoCI k‖ ≤ (1 / ((n : ℝ) + 1)) * ‖c‖ := by
  have hgeom : Summable (fun k : ℕ => (δSeq n * ‖c‖) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnorm : ‖∑' k : ℕ, (δSeq n * (1 / 2 : ℝ) ^ k * c k) • monoCI k‖ ≤
      ∑' k : ℕ, (δSeq n * ‖c‖) * (1 / 2 : ℝ) ^ k := by
    calc ‖∑' k : ℕ, (δSeq n * (1 / 2 : ℝ) ^ k * c k) • monoCI k‖
        ≤ ∑' k : ℕ, ‖(δSeq n * (1 / 2 : ℝ) ^ k * c k) • monoCI k‖ :=
          norm_tsum_le_tsum_norm (summable_norm_A_term n c)
      _ ≤ ∑' k : ℕ, (δSeq n * ‖c‖) * (1 / 2 : ℝ) ^ k :=
          Summable.tsum_le_tsum (norm_A_term_le n c) (summable_norm_A_term n c) hgeom
  have htsum : ∑' k : ℕ, (δSeq n * ‖c‖) * (1 / 2 : ℝ) ^ k = (1 / ((n : ℝ) + 1)) * ‖c‖ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    unfold δSeq
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hn1]
    ring
  exact htsum ▸ hnorm

private noncomputable def mapA (n : ℕ) : H2 →L[ℝ] CI :=
  LinearMap.mkContinuous
    { toFun := fun c => ∑' k : ℕ, (δSeq n * (1 / 2 : ℝ) ^ k * c k) • monoCI k
      map_add' := fun c₁ c₂ => by
        have hrew : (fun k : ℕ => (δSeq n * (1 / 2 : ℝ) ^ k * (c₁ + c₂) k) • monoCI k) =
            fun k => (δSeq n * (1 / 2 : ℝ) ^ k * c₁ k) • monoCI k +
              (δSeq n * (1 / 2 : ℝ) ^ k * c₂ k) • monoCI k := by
          funext k
          simp only [lp.coeFn_add, Pi.add_apply, mul_add, add_smul]
        rw [hrew]
        exact (summable_A_term n c₁).tsum_add (summable_A_term n c₂)
      map_smul' := fun r c => by
        simp only [RingHom.id_apply]
        have hrew : (fun k : ℕ => (δSeq n * (1 / 2 : ℝ) ^ k * (r • c) k) • monoCI k) =
            fun k => r • ((δSeq n * (1 / 2 : ℝ) ^ k * c k) • monoCI k) := by
          funext k
          simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
          congr 1; ring
        rw [hrew]
        exact ((summable_A_term n c).hasSum.const_smul r).tsum_eq }
    (1 / ((n : ℝ) + 1))
    (mapA_bound n)

private lemma norm_mapA_le (n : ℕ) : ‖mapA n‖ ≤ 1 / ((n : ℝ) + 1) :=
  ContinuousLinearMap.opNorm_le_bound (mapA n) (by positivity) (mapA_bound n)

private lemma mapA_single (n k : ℕ) :
    mapA n (lp.single (E := fun _ : ℕ => ℝ) 2 k (1 : ℝ)) =
      (δSeq n * (1 / 2 : ℝ) ^ k) • monoCI k := by
  change ∑' j : ℕ, (δSeq n * (1 / 2 : ℝ) ^ j * (lp.single (E := fun _ : ℕ => ℝ) 2 k (1 : ℝ)) j) • monoCI j = _
  rw [tsum_eq_single k]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

private abbrev E2 : Type := WithLp 2 (CI × H2)

private lemma E2_ext {z₁ z₂ : E2} (h1 : (WithLp.ofLp z₁).1 = (WithLp.ofLp z₂).1)
    (h2 : (WithLp.ofLp z₁).2 = (WithLp.ofLp z₂).2) : z₁ = z₂ :=
  (WithLp.equiv 2 (CI × H2)).injective (Prod.ext h1 h2)

private lemma norm_E2_fst_le (z : E2) : ‖(WithLp.ofLp z).1‖ ≤ ‖z‖ := by
  change ‖WithLp.fst z‖ ≤ ‖z‖
  rw [WithLp.prod_norm_eq_of_L2]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖WithLp.snd z‖])

private lemma norm_E2_snd_le (z : E2) : ‖(WithLp.ofLp z).2‖ ≤ ‖z‖ := by
  change ‖WithLp.snd z‖ ≤ ‖z‖
  rw [WithLp.prod_norm_eq_of_L2]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖WithLp.fst z‖])

private lemma mapF_bound (n : ℕ) (z : E2) :
    ‖(WithLp.ofLp z).1 + mapA n (WithLp.ofLp z).2‖ ≤ (1 + 1 / ((n : ℝ) + 1)) * ‖z‖ := by
  have hA : ‖mapA n (WithLp.ofLp z).2‖ ≤ (1 / ((n : ℝ) + 1)) * ‖z‖ :=
    le_trans ((mapA n).le_opNorm _)
      (mul_le_mul (norm_mapA_le n) (norm_E2_snd_le z) (norm_nonneg _) (by positivity))
  calc ‖(WithLp.ofLp z).1 + mapA n (WithLp.ofLp z).2‖
      ≤ ‖(WithLp.ofLp z).1‖ + ‖mapA n (WithLp.ofLp z).2‖ := norm_add_le _ _
    _ ≤ ‖z‖ + (1 / ((n : ℝ) + 1)) * ‖z‖ := add_le_add (norm_E2_fst_le z) hA
    _ = (1 + 1 / ((n : ℝ) + 1)) * ‖z‖ := by ring

private noncomputable def mapF (n : ℕ) : E2 →L[ℝ] CI :=
  LinearMap.mkContinuous
    { toFun := fun z => (WithLp.ofLp z).1 + mapA n (WithLp.ofLp z).2
      map_add' := fun z₁ z₂ => by
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, map_add]
        abel
      map_smul' := fun r z => by
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply,
          smul_add] }
    (1 + 1 / ((n : ℝ) + 1))
    (mapF_bound n)

private noncomputable def kerF (n : ℕ) : Submodule ℝ E2 :=
  LinearMap.ker (mapF n).toLinearMap

private instance instIsClosedKerF (n : ℕ) : IsClosed (kerF n : Set E2) :=
  isClosed_eq (mapF n).continuous continuous_const

private noncomputable def Xn (n : ℕ) : Type := E2 ⧸ kerF n

private noncomputable instance instNormedAddCommGroupXn (n : ℕ) : NormedAddCommGroup (Xn n) :=
  Submodule.Quotient.normedAddCommGroup (kerF n)

private noncomputable instance instNormedSpaceXn (n : ℕ) : NormedSpace ℝ (Xn n) :=
  Submodule.Quotient.normedSpace (kerF n) ℝ

private noncomputable instance instCompleteSpaceXn (n : ℕ) : CompleteSpace (Xn n) :=
  Submodule.Quotient.completeSpace (kerF n)

private noncomputable def mkQn (n : ℕ) : E2 →L[ℝ] Xn n :=
  LinearMap.mkContinuous
    { toFun := fun z => (Submodule.Quotient.mk z : E2 ⧸ kerF n)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun z => by
      rw [one_mul]
      exact Submodule.Quotient.norm_mk_le (kerF n) z)

private lemma mkQn_surjective (n : ℕ) : Function.Surjective (mkQn n) :=
  Submodule.Quotient.mk_surjective (kerF n)

private lemma norm_mkQn_lt (n : ℕ) (x : Xn n) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : E2, mkQn n z = x ∧ ‖z‖ < ‖x‖ + ε :=
  Submodule.Quotient.norm_mk_lt (S := kerF n) x hε

private lemma mkQn_eq_zero_of_mem (n : ℕ) {z : E2} (hz : z ∈ kerF n) : mkQn n z = 0 :=
  (Submodule.Quotient.mk_eq_zero (kerF n)).mpr hz

private lemma norm_mkQn_le (n : ℕ) : ‖mkQn n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound (mkQn n) zero_le_one fun z => by
    rw [one_mul]; exact Submodule.Quotient.norm_mk_le (kerF n) z

private lemma norm_comp_mkQn (n : ℕ) (φ : Xn n →L[ℝ] ℝ) :
    ‖φ.comp (mkQn n)‖ = ‖φ‖ := by
  apply le_antisymm
  · calc ‖φ.comp (mkQn n)‖ ≤ ‖φ‖ * ‖mkQn n‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left (norm_mkQn_le n) (norm_nonneg φ)
      _ = ‖φ‖ := mul_one _
  · refine ContinuousLinearMap.opNorm_le_bound φ (norm_nonneg (φ.comp (mkQn n))) fun x => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    by_cases h0 : ‖φ.comp (mkQn n)‖ = 0
    · obtain ⟨z, rfl, _⟩ := norm_mkQn_lt n x zero_lt_one
      have hval : φ (mkQn n z) = 0 := by
        have hle := (φ.comp (mkQn n)).le_opNorm z
        rw [h0, zero_mul] at hle
        exact norm_le_zero_iff.mp hle
      rw [hval, norm_zero, h0, zero_mul, zero_add]
      exact hε.le
    · have hpos : 0 < ‖φ.comp (mkQn n)‖ :=
        lt_of_le_of_ne (norm_nonneg (φ.comp (mkQn n))) (Ne.symm h0)
      obtain ⟨z, hz, hzn⟩ := norm_mkQn_lt n x (div_pos hε hpos)
      calc ‖φ x‖ = ‖(φ.comp (mkQn n)) z‖ := by rw [← hz]; rfl
        _ ≤ ‖φ.comp (mkQn n)‖ * ‖z‖ := (φ.comp (mkQn n)).le_opNorm z
        _ ≤ ‖φ.comp (mkQn n)‖ * (‖x‖ + ε / ‖φ.comp (mkQn n)‖) :=
            mul_le_mul_of_nonneg_left hzn.le hpos.le
        _ = ‖φ.comp (mkQn n)‖ * ‖x‖ + ε := by field_simp [hpos.ne']

private noncomputable def inlE2 : CI →L[ℝ] E2 :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 (u, (0 : H2))
      map_add' := fun u₁ u₂ => E2_ext rfl (by simp)
      map_smul' := fun r u => E2_ext rfl (by simp) }
    1
    (fun u => by
      rw [one_mul, WithLp.prod_norm_eq_of_L2]
      simp [Real.sqrt_sq (norm_nonneg u)])

private noncomputable def inrE2 : H2 →L[ℝ] E2 :=
  LinearMap.mkContinuous
    { toFun := fun c => WithLp.toLp 2 ((0 : CI), c)
      map_add' := fun c₁ c₂ => E2_ext (by simp) rfl
      map_smul' := fun r c => E2_ext (by simp) rfl }
    1
    (fun c => by
      rw [one_mul, WithLp.prod_norm_eq_of_L2]
      simp [Real.sqrt_sq (norm_nonneg c)])

private lemma norm_E2_dual_sq (ψ : E2 →L[ℝ] ℝ) :
    ‖ψ‖ ^ 2 = ‖ψ.comp inlE2‖ ^ 2 + ‖ψ.comp inrE2‖ ^ 2 := by
  let μ := ψ.comp inlE2
  let d := ψ.comp inrE2
  have hψ_split : ∀ z : E2, ψ z = μ (WithLp.ofLp z).1 + d (WithLp.ofLp z).2 := by
    intro z
    have hz : z = inlE2 (WithLp.ofLp z).1 + inrE2 (WithLp.ofLp z).2 :=
      E2_ext (by simp [inlE2, inrE2]) (by simp [inlE2, inrE2])
    conv_lhs => rw [hz]
    rw [map_add]
    rfl
  apply le_antisymm
  · have hle : ‖ψ‖ ≤ Real.sqrt (‖μ‖ ^ 2 + ‖d‖ ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound ψ (Real.sqrt_nonneg _) fun z => ?_
      rw [hψ_split z, Real.norm_eq_abs, WithLp.prod_norm_eq_of_L2]
      have h1 : |μ (WithLp.ofLp z).1 + d (WithLp.ofLp z).2| ≤
          ‖μ‖ * ‖(WithLp.ofLp z).1‖ + ‖d‖ * ‖(WithLp.ofLp z).2‖ :=
        le_trans (abs_add_le _ _) (add_le_add (μ.le_opNorm _) (d.le_opNorm _))
      have h2 : (‖μ‖ * ‖(WithLp.ofLp z).1‖ + ‖d‖ * ‖(WithLp.ofLp z).2‖) ^ 2 ≤
          (‖μ‖ ^ 2 + ‖d‖ ^ 2) * (‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2) := by
        nlinarith [sq_nonneg (‖μ‖ * ‖(WithLp.ofLp z).2‖ - ‖d‖ * ‖(WithLp.ofLp z).1‖)]
      have h3 : ‖μ‖ * ‖(WithLp.ofLp z).1‖ + ‖d‖ * ‖(WithLp.ofLp z).2‖ ≤
          Real.sqrt (‖μ‖ ^ 2 + ‖d‖ ^ 2) *
            Real.sqrt (‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.le_sqrt_of_sq_le h2
      exact le_trans h1 h3
    calc ‖ψ‖ ^ 2 ≤ (Real.sqrt (‖μ‖ ^ 2 + ‖d‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg ψ) hle 2
      _ = ‖μ‖ ^ 2 + ‖d‖ ^ 2 := Real.sq_sqrt (by positivity)
  · have h_approx : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (L : E →L[ℝ] ℝ) {ε : ℝ}, 0 < ε → ∃ v : E, ‖v‖ ≤ 1 ∧ ‖L‖ - ε ≤ L v := by
      intro E _ _ L ε hε
      by_cases hL : ‖L‖ = 0
      · refine ⟨0, by simp, ?_⟩
        rw [hL, map_zero]; linarith
      · by_contra hno
        push Not at hno
        have hbound : ‖L‖ ≤ ‖L‖ - ε := by
          refine ContinuousLinearMap.opNorm_le_bound L (by
            have h0 := hno 0 (by simp)
            rw [map_zero] at h0; linarith) fun x => ?_
          by_cases hx : x = 0
          · subst hx; simp
          · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
            have hunit : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
                inv_mul_cancel₀ hxpos.ne']
            have hpos := hno (‖x‖⁻¹ • x) hunit
            have hneg := hno (-(‖x‖⁻¹ • x)) (by rwa [norm_neg])
            rw [map_smul, smul_eq_mul] at hpos
            rw [map_neg, map_smul, smul_eq_mul] at hneg
            have habs : |‖x‖⁻¹ * L x| ≤ ‖L‖ - ε := abs_le.mpr ⟨by linarith, by linarith⟩
            rw [abs_mul, abs_of_pos (inv_pos.mpr hxpos), inv_mul_le_iff₀ hxpos] at habs
            simpa [Real.norm_eq_abs, mul_comm] using habs
        linarith
    have hge : ∀ ε : ℝ, 0 < ε →
        ‖μ‖ ^ 2 + ‖d‖ ^ 2 - ε * (‖μ‖ + ‖d‖) ≤ ‖ψ‖ * Real.sqrt (‖μ‖ ^ 2 + ‖d‖ ^ 2) := by
      intro ε hε
      obtain ⟨u, hu1, huL⟩ := h_approx μ hε
      obtain ⟨c, hc1, hcL⟩ := h_approx d hε
      let z : E2 := WithLp.toLp 2 (‖μ‖ • u, ‖d‖ • c)
      have hzn : ‖z‖ ≤ Real.sqrt (‖μ‖ ^ 2 + ‖d‖ ^ 2) := by
        rw [WithLp.prod_norm_eq_of_L2]
        refine Real.sqrt_le_sqrt ?_
        have h1 : ‖(WithLp.ofLp z).1‖ ^ 2 ≤ ‖μ‖ ^ 2 := by
          change ‖‖μ‖ • u‖ ^ 2 ≤ ‖μ‖ ^ 2
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg μ), mul_pow]
          have : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
          nlinarith [sq_nonneg ‖μ‖]
        have h2 : ‖(WithLp.ofLp z).2‖ ^ 2 ≤ ‖d‖ ^ 2 := by
          change ‖‖d‖ • c‖ ^ 2 ≤ ‖d‖ ^ 2
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg d), mul_pow]
          have : ‖c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c]
          nlinarith [sq_nonneg ‖d‖]
        exact add_le_add h1 h2
      have hval : ‖μ‖ ^ 2 + ‖d‖ ^ 2 - ε * (‖μ‖ + ‖d‖) ≤ ψ z := by
        rw [hψ_split z]
        change ‖μ‖ ^ 2 + ‖d‖ ^ 2 - ε * (‖μ‖ + ‖d‖) ≤ μ (‖μ‖ • u) + d (‖d‖ • c)
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        nlinarith [norm_nonneg μ, norm_nonneg d]
      calc ‖μ‖ ^ 2 + ‖d‖ ^ 2 - ε * (‖μ‖ + ‖d‖) ≤ ψ z := hval
        _ ≤ ‖ψ z‖ := le_abs_self _
        _ ≤ ‖ψ‖ * ‖z‖ := ψ.le_opNorm z
        _ ≤ ‖ψ‖ * Real.sqrt (‖μ‖ ^ 2 + ‖d‖ ^ 2) := mul_le_mul_of_nonneg_left hzn (norm_nonneg ψ)
    have hmain : ‖μ‖ ^ 2 + ‖d‖ ^ 2 ≤ ‖ψ‖ * Real.sqrt (‖μ‖ ^ 2 + ‖d‖ ^ 2) := by
      by_contra hlt
      push Not at hlt
      set gap := ‖μ‖ ^ 2 + ‖d‖ ^ 2 - ‖ψ‖ * Real.sqrt (‖μ‖ ^ 2 + ‖d‖ ^ 2)
      have hgap : 0 < gap := sub_pos.mpr hlt
      have hsum_pos : 0 < ‖μ‖ + ‖d‖ + 1 := by linarith [norm_nonneg μ, norm_nonneg d]
      have hε : 0 < gap / (2 * (‖μ‖ + ‖d‖ + 1)) := by positivity
      have h := hge _ hε
      have hmul : gap / (2 * (‖μ‖ + ‖d‖ + 1)) * (‖μ‖ + ‖d‖) ≤ gap / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg μ, norm_nonneg d]
      linarith
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ ‖μ‖ ^ 2 + ‖d‖ ^ 2 by positivity) with h0 | hpos
    · rw [← h0]; exact sq_nonneg ‖ψ‖
    · have hsqrt_pos : 0 < Real.sqrt (‖μ‖ ^ 2 + ‖d‖ ^ 2) := Real.sqrt_pos.mpr hpos
      have hle_sqrt : Real.sqrt (‖μ‖ ^ 2 + ‖d‖ ^ 2) ≤ ‖ψ‖ := by
        nlinarith [Real.sq_sqrt hpos.le]
      calc ‖μ‖ ^ 2 + ‖d‖ ^ 2 = (Real.sqrt (‖μ‖ ^ 2 + ‖d‖ ^ 2)) ^ 2 := (Real.sq_sqrt hpos.le).symm
        _ ≤ ‖ψ‖ ^ 2 := pow_le_pow_left₀ hsqrt_pos.le hle_sqrt 2

private lemma ker_relation_Xn (n : ℕ) (φ : Xn n →L[ℝ] ℝ) :
    (φ.comp (mkQn n)).comp inrE2 = ((φ.comp (mkQn n)).comp inlE2).comp (mapA n) := by
  ext c
  let z : E2 := WithLp.toLp 2 (-mapA n c, c)
  have hz_ker : z ∈ kerF n := by
    change -mapA n c + mapA n c = 0
    exact neg_add_cancel _
  have hmk0 : mkQn n z = 0 := mkQn_eq_zero_of_mem n hz_ker
  have hz_split : z = inlE2 (-mapA n c) + inrE2 c :=
    E2_ext (by simp [z, inlE2, inrE2]) (by simp [z, inlE2, inrE2])
  have h0 : (φ.comp (mkQn n)) z = 0 := by
    change φ (mkQn n z) = 0
    rw [hmk0, map_zero]
  rw [hz_split, map_add] at h0
  have hneg : (φ.comp (mkQn n)) (inlE2 (-mapA n c)) = -((φ.comp (mkQn n)) (inlE2 (mapA n c))) := by
    rw [map_neg, map_neg]
  rw [hneg] at h0
  change (φ.comp (mkQn n)) (inrE2 c) = (φ.comp (mkQn n)) (inlE2 (mapA n c))
  linarith

private lemma norm_dual_Xn_sq (n : ℕ) (φ : Xn n →L[ℝ] ℝ) :
    ‖φ‖ ^ 2 = ‖(φ.comp (mkQn n)).comp inlE2‖ ^ 2 + ‖(φ.comp (mkQn n)).comp inrE2‖ ^ 2 := by
  rw [← norm_comp_mkQn n φ]
  exact norm_E2_dual_sq (φ.comp (mkQn n))

private lemma dual_H2_parallelogram (d₁ d₂ : H2 →L[ℝ] ℝ) :
    ‖d₁ + d₂‖ ^ 2 + ‖d₁ - d₂‖ ^ 2 = 2 * ‖d₁‖ ^ 2 + 2 * ‖d₂‖ ^ 2 := by
  let e := (InnerProductSpace.toDual ℝ H2).symm
  have h := parallelogram_law_with_norm (𝕜 := ℝ) (e d₁) (e d₂)
  have h1 : ‖e d₁ + e d₂‖ = ‖d₁ + d₂‖ := by rw [← map_add]; exact e.norm_map _
  have h2 : ‖e d₁ - e d₂‖ = ‖d₁ - d₂‖ := by rw [← map_sub]; exact e.norm_map _
  have h3 : ‖e d₁‖ = ‖d₁‖ := e.norm_map _
  have h4 : ‖e d₂‖ = ‖d₂‖ := e.norm_map _
  rw [h1, h2, h3, h4] at h
  nlinarith

private lemma CI_dual_eq_of_mono_eq {μ₁ μ₂ : CI →L[ℝ] ℝ}
    (h : ∀ k : ℕ, μ₁ (monoCI k) = μ₂ (monoCI k)) : μ₁ = μ₂ := by
  have hpoly : ∀ p : Polynomial ℝ,
      μ₁ ⟨fun t : I01 => p.eval t.1, p.continuous.comp continuous_subtype_val⟩ =
      μ₂ ⟨fun t : I01 => p.eval t.1, p.continuous.comp continuous_subtype_val⟩ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      have heq : (⟨fun t : I01 => (p + q).eval t.1, (p + q).continuous.comp continuous_subtype_val⟩ : CI) =
          ⟨fun t : I01 => p.eval t.1, p.continuous.comp continuous_subtype_val⟩ +
          ⟨fun t : I01 => q.eval t.1, q.continuous.comp continuous_subtype_val⟩ := by
        ext t; simp
      rw [heq, map_add, map_add, ihp, ihq]
    | monomial k a =>
      have heq : (⟨fun t : I01 => (Polynomial.monomial k a).eval t.1,
            (Polynomial.monomial k a).continuous.comp continuous_subtype_val⟩ : CI) =
          a • monoCI k := by
        ext t; simp [monoCI, Polynomial.eval_monomial]
      rw [heq, map_smul, map_smul, h k]
  ext f
  apply eq_of_abs_sub_le_all
  intro ε hε
  let M : ℝ := ‖μ₁ - μ₂‖ + 1
  have hMpos : 0 < M := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 f (ε / M) (div_pos hε hMpos)
  let pf : CI := p.toContinuousMapOn (Set.Icc (0 : ℝ) 1)
  have hpf_eq : (μ₁ - μ₂) pf = 0 := by
    change μ₁ pf - μ₂ pf = 0
    have hpf_def : pf = ⟨fun t : I01 => p.eval t.1, p.continuous.comp continuous_subtype_val⟩ := by
      ext t; rfl
    rw [hpf_def, hpoly p, sub_self]
  have hdist : ‖f - pf‖ < ε / M := by
    rw [norm_sub_rev]
    exact hp
  have hval : |μ₁ f - μ₂ f| = |(μ₁ - μ₂) (f - pf)| := by
    rw [map_sub, hpf_eq, sub_zero]
    rfl
  rw [hval]
  calc |(μ₁ - μ₂) (f - pf)| = ‖(μ₁ - μ₂) (f - pf)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖μ₁ - μ₂‖ * ‖f - pf‖ := (μ₁ - μ₂).le_opNorm _
    _ ≤ ‖μ₁ - μ₂‖ * (ε / M) := mul_le_mul_of_nonneg_left hdist.le (norm_nonneg (μ₁ - μ₂))
    _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_right (by linarith) (div_pos hε hMpos).le
    _ = ε := mul_div_cancel₀ ε hMpos.ne'

private lemma strictConvex_dual_Xn (n : ℕ) {φ₁ φ₂ : Xn n →L[ℝ] ℝ}
    (h1 : ‖φ₁‖ = 1) (h2 : ‖φ₂‖ = 1) (h12 : ‖φ₁ + φ₂‖ = 2) : φ₁ = φ₂ := by
  let μ₁ := (φ₁.comp (mkQn n)).comp inlE2
  let μ₂ := (φ₂.comp (mkQn n)).comp inlE2
  let d₁ := (φ₁.comp (mkQn n)).comp inrE2
  let d₂ := (φ₂.comp (mkQn n)).comp inrE2
  have hsq1 : ‖μ₁‖ ^ 2 + ‖d₁‖ ^ 2 = 1 := by
    have := norm_dual_Xn_sq n φ₁; rw [h1, one_pow] at this; exact this.symm
  have hsq2 : ‖μ₂‖ ^ 2 + ‖d₂‖ ^ 2 = 1 := by
    have := norm_dual_Xn_sq n φ₂; rw [h2, one_pow] at this; exact this.symm
  have hsq12 : ‖μ₁ + μ₂‖ ^ 2 + ‖d₁ + d₂‖ ^ 2 = 4 := by
    have := norm_dual_Xn_sq n (φ₁ + φ₂)
    have hcomp_add_l : (((φ₁ + φ₂).comp (mkQn n)).comp inlE2) = μ₁ + μ₂ := by ext u; rfl
    have hcomp_add_r : (((φ₁ + φ₂).comp (mkQn n)).comp inrE2) = d₁ + d₂ := by ext c; rfl
    rw [h12, hcomp_add_l, hcomp_add_r] at this
    linarith
  have hμ_le : ‖μ₁ + μ₂‖ ^ 2 ≤ 2 * ‖μ₁‖ ^ 2 + 2 * ‖μ₂‖ ^ 2 := by
    have ht := norm_add_le μ₁ μ₂
    have hsq : ‖μ₁ + μ₂‖ ^ 2 ≤ (‖μ₁‖ + ‖μ₂‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ht 2
    nlinarith [sq_nonneg (‖μ₁‖ - ‖μ₂‖)]
  have hpar := dual_H2_parallelogram d₁ d₂
  have hd_zero : ‖d₁ - d₂‖ ^ 2 ≤ 0 := by linarith
  have hd_eq : d₁ = d₂ := sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (d₁ - d₂)]))
  have hμ_mono : ∀ k : ℕ, μ₁ (monoCI k) = μ₂ (monoCI k) := by
    intro k
    have hk : d₁ (lp.single (E := fun _ : ℕ => ℝ) 2 k (1 : ℝ)) =
        d₂ (lp.single (E := fun _ : ℕ => ℝ) 2 k (1 : ℝ)) := by rw [hd_eq]
    have hr1 := ker_relation_Xn n φ₁
    have hr2 := ker_relation_Xn n φ₂
    have he1 : d₁ (lp.single (E := fun _ : ℕ => ℝ) 2 k (1 : ℝ)) =
        (δSeq n * (1 / 2 : ℝ) ^ k) * μ₁ (monoCI k) := by
      change ((φ₁.comp (mkQn n)).comp inrE2) (lp.single (E := fun _ : ℕ => ℝ) 2 k 1) = _
      rw [hr1]
      change μ₁ (mapA n (lp.single (E := fun _ : ℕ => ℝ) 2 k 1)) = _
      rw [mapA_single, map_smul, smul_eq_mul]
    have he2 : d₂ (lp.single (E := fun _ : ℕ => ℝ) 2 k (1 : ℝ)) =
        (δSeq n * (1 / 2 : ℝ) ^ k) * μ₂ (monoCI k) := by
      change ((φ₂.comp (mkQn n)).comp inrE2) (lp.single (E := fun _ : ℕ => ℝ) 2 k 1) = _
      rw [hr2]
      change μ₂ (mapA n (lp.single (E := fun _ : ℕ => ℝ) 2 k 1)) = _
      rw [mapA_single, map_smul, smul_eq_mul]
    rw [he1, he2] at hk
    have hcoef : δSeq n * (1 / 2 : ℝ) ^ k ≠ 0 :=
      mul_ne_zero (δSeq_pos n).ne' (pow_ne_zero k (by norm_num))
    exact mul_left_cancel₀ hcoef hk
  have hμ_eq : μ₁ = μ₂ := CI_dual_eq_of_mono_eq hμ_mono
  ext x
  obtain ⟨z, rfl⟩ := mkQn_surjective n x
  have hz : z = inlE2 (WithLp.ofLp z).1 + inrE2 (WithLp.ofLp z).2 :=
    E2_ext (by simp [inlE2, inrE2]) (by simp [inlE2, inrE2])
  have h1z : φ₁ (mkQn n z) = μ₁ (WithLp.ofLp z).1 + d₁ (WithLp.ofLp z).2 := by
    change (φ₁.comp (mkQn n)) z = _
    conv_lhs => rw [hz]
    rw [map_add]; rfl
  have h2z : φ₂ (mkQn n z) = μ₂ (WithLp.ofLp z).1 + d₂ (WithLp.ofLp z).2 := by
    change (φ₂.comp (mkQn n)) z = _
    conv_lhs => rw [hz]
    rw [map_add]; rfl
  rw [h1z, h2z, hμ_eq, hd_eq]

private noncomputable def liftDualToXnLM (n : ℕ) (μ : CI →L[ℝ] ℝ) : Xn n →ₗ[ℝ] ℝ :=
  (kerF n).liftQ (μ.comp (mapF n)).toLinearMap (by
    intro z hz
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    have h0 : mapF n z = 0 := hz
    rw [h0, map_zero])

private lemma liftDualToXnLM_mk (n : ℕ) (μ : CI →L[ℝ] ℝ) (z : E2) :
    liftDualToXnLM n μ (mkQn n z) = μ (mapF n z) := rfl

private lemma liftDualToXn_bound (n : ℕ) (μ : CI →L[ℝ] ℝ) (x : Xn n) :
    ‖liftDualToXnLM n μ x‖ ≤ ((1 + 1 / ((n : ℝ) + 1)) * ‖μ‖) * ‖x‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hC : 0 < (1 + 1 / ((n : ℝ) + 1)) * ‖μ‖ + 1 := by positivity
  obtain ⟨z, rfl, hzn⟩ := norm_mkQn_lt n x (div_pos hε hC)
  rw [liftDualToXnLM_mk, Real.norm_eq_abs]
  have hFz : ‖mapF n z‖ ≤ (1 + 1 / ((n : ℝ) + 1)) * ‖z‖ := mapF_bound n z
  calc |μ (mapF n z)| = ‖μ (mapF n z)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖μ‖ * ‖mapF n z‖ := μ.le_opNorm _
    _ ≤ ‖μ‖ * ((1 + 1 / ((n : ℝ) + 1)) * ‖z‖) := mul_le_mul_of_nonneg_left hFz (norm_nonneg μ)
    _ = (1 + 1 / ((n : ℝ) + 1)) * ‖μ‖ * ‖z‖ := by ring
    _ ≤ (1 + 1 / ((n : ℝ) + 1)) * ‖μ‖ *
        (‖mkQn n z‖ + ε / ((1 + 1 / ((n : ℝ) + 1)) * ‖μ‖ + 1)) :=
        mul_le_mul_of_nonneg_left hzn.le (by positivity)
    _ ≤ (1 + 1 / ((n : ℝ) + 1)) * ‖μ‖ * ‖mkQn n z‖ + ε := by
        have hfrac : (1 + 1 / ((n : ℝ) + 1)) * ‖μ‖ *
            (ε / ((1 + 1 / ((n : ℝ) + 1)) * ‖μ‖ + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ hC]
          nlinarith [hε]
        linarith

private noncomputable def liftDualToXn (n : ℕ) (μ : CI →L[ℝ] ℝ) : Xn n →L[ℝ] ℝ :=
  (liftDualToXnLM n μ).mkContinuous ((1 + 1 / ((n : ℝ) + 1)) * ‖μ‖) (liftDualToXn_bound n μ)

private lemma norm_liftDualToXn_le (n : ℕ) (μ : CI →L[ℝ] ℝ) :
    ‖liftDualToXn n μ‖ ≤ (1 + 1 / ((n : ℝ) + 1)) * ‖μ‖ :=
  ContinuousLinearMap.opNorm_le_bound (liftDualToXn n μ) (by positivity) (liftDualToXn_bound n μ)

private lemma liftDualToXn_add (n : ℕ) (μ₁ μ₂ : CI →L[ℝ] ℝ) :
    liftDualToXn n (μ₁ + μ₂) = liftDualToXn n μ₁ + liftDualToXn n μ₂ := by
  ext x
  obtain ⟨z, rfl⟩ := mkQn_surjective n x
  change μ₁ (mapF n z) + μ₂ (mapF n z) = μ₁ (mapF n z) + μ₂ (mapF n z)
  rfl

private lemma liftDualToXn_smul (n : ℕ) (r : ℝ) (μ : CI →L[ℝ] ℝ) :
    liftDualToXn n (r • μ) = r • liftDualToXn n μ := by
  ext x
  obtain ⟨z, rfl⟩ := mkQn_surjective n x
  change r * μ (mapF n z) = r * μ (mapF n z)
  rfl

private noncomputable def ΦnInvFun (n : ℕ) (φ : Xn n →L[ℝ] ℝ) : CI →L[ℝ] ℝ :=
  (φ.comp (mkQn n)).comp inlE2

private lemma ΦnInvFun_add (n : ℕ) (φ₁ φ₂ : Xn n →L[ℝ] ℝ) :
    ΦnInvFun n (φ₁ + φ₂) = ΦnInvFun n φ₁ + ΦnInvFun n φ₂ := by
  ext u; rfl

private lemma ΦnInvFun_smul (n : ℕ) (r : ℝ) (φ : Xn n →L[ℝ] ℝ) :
    ΦnInvFun n (r • φ) = r • ΦnInvFun n φ := by
  ext u; rfl

private lemma norm_ΦnInvFun_le (n : ℕ) (φ : Xn n →L[ℝ] ℝ) :
    ‖ΦnInvFun n φ‖ ≤ ‖φ‖ := by
  have h := norm_dual_Xn_sq n φ
  have hsq : ‖ΦnInvFun n φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    change ‖(φ.comp (mkQn n)).comp inlE2‖ ^ 2 ≤ ‖φ‖ ^ 2
    linarith [sq_nonneg ‖(φ.comp (mkQn n)).comp inrE2‖]
  nlinarith [norm_nonneg φ, norm_nonneg (ΦnInvFun n φ)]

private lemma ΦnInvFun_liftDualToXn (n : ℕ) (μ : CI →L[ℝ] ℝ) :
    ΦnInvFun n (liftDualToXn n μ) = μ := by
  ext u
  change μ ((WithLp.ofLp (inlE2 u)).1 + mapA n (WithLp.ofLp (inlE2 u)).2) = μ u
  have h : (WithLp.ofLp (inlE2 u)).1 + mapA n (WithLp.ofLp (inlE2 u)).2 = u := by
    simp [inlE2]
  rw [h]

private lemma norm_liftDualToXn_bounds (n : ℕ) (μ : CI →L[ℝ] ℝ) :
    ‖μ‖ ≤ ‖liftDualToXn n μ‖ ∧ ‖liftDualToXn n μ‖ ≤ (1 + 1 / ((n : ℝ) + 1)) * ‖μ‖ := by
  constructor
  · have h := norm_ΦnInvFun_le n (liftDualToXn n μ)
    rwa [ΦnInvFun_liftDualToXn] at h
  · exact norm_liftDualToXn_le n μ

/-! ### Section 3: The ℓ₂-sum `X = (⊕_n X_n)_{ℓ₂}` and `OMA.solution` -/

private noncomputable abbrev XBig : Type := lp (fun n : ℕ => Xn n) 2

private lemma lp_finset_sum_apply {s : Finset ℕ} (f : ℕ → XBig) (k : ℕ) :
    (∑ n ∈ s, f n) k = ∑ n ∈ s, (f n) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

private noncomputable def coordDual (φ : XBig →L[ℝ] ℝ) (n : ℕ) : Xn n →L[ℝ] ℝ :=
  φ.comp (lp.singleContinuousLinearMap (E := fun m => Xn m) (p := 2) (𝕜 := ℝ) n)

private lemma coordDual_summable_and_tsum (φ : XBig →L[ℝ] ℝ) :
    Summable (fun n : ℕ => ‖coordDual φ n‖ ^ 2) ∧
    ∑' n : ℕ, ‖coordDual φ n‖ ^ 2 = ‖φ‖ ^ 2 := by
  have h_approx : ∀ (n : ℕ) {ε : ℝ}, 0 < ε →
      ∃ v : Xn n, ‖v‖ ≤ 1 ∧ ‖coordDual φ n‖ - ε ≤ coordDual φ n v := by
    intro n ε hε
    by_cases hL : ‖coordDual φ n‖ = 0
    · refine ⟨0, by simp, ?_⟩
      rw [hL, map_zero]; linarith
    · by_contra hno
      push Not at hno
      have hbound : ‖coordDual φ n‖ ≤ ‖coordDual φ n‖ - ε := by
        refine ContinuousLinearMap.opNorm_le_bound (coordDual φ n) (by
          have h0 := hno 0 (by simp); rw [map_zero] at h0; linarith) fun x => ?_
        by_cases hx : x = 0
        · subst hx; simp
        · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
          have hunit : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
              inv_mul_cancel₀ hxpos.ne']
          have hpos := hno (‖x‖⁻¹ • x) hunit
          have hneg := hno (-(‖x‖⁻¹ • x)) (by rwa [norm_neg])
          rw [map_smul, smul_eq_mul] at hpos
          rw [map_neg, map_smul, smul_eq_mul] at hneg
          have habs : |‖x‖⁻¹ * coordDual φ n x| ≤ ‖coordDual φ n‖ - ε :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          rw [abs_mul, abs_of_pos (inv_pos.mpr hxpos), inv_mul_le_iff₀ hxpos] at habs
          simpa [Real.norm_eq_abs, mul_comm] using habs
      linarith
  have hfin_le : ∀ s : Finset ℕ, ∑ n ∈ s, ‖coordDual φ n‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    intro s
    have hge : ∀ ε : ℝ, 0 < ε →
        (∑ n ∈ s, ‖coordDual φ n‖ ^ 2) - ε * (∑ n ∈ s, ‖coordDual φ n‖) ≤
        ‖φ‖ * Real.sqrt (∑ n ∈ s, ‖coordDual φ n‖ ^ 2) := by
      intro ε hε
      choose v hv1 hvL using fun n => h_approx n hε
      let x : XBig := ∑ n ∈ s, lp.single (E := fun m => Xn m) 2 n (‖coordDual φ n‖ • v n)
      have hxn : ‖x‖ ≤ Real.sqrt (∑ n ∈ s, ‖coordDual φ n‖ ^ 2) := by
        have hxsq : ‖x‖ ^ 2 = ∑ n ∈ s, ‖‖coordDual φ n‖ • v n‖ ^ 2 := by
          have hnorm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
          simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
          rw [hnorm]
          rw [tsum_eq_sum (s := s)]
          · refine Finset.sum_congr rfl fun n hn => ?_
            have hxn_eq : x n = ‖coordDual φ n‖ • v n := by
              dsimp only [x]
              rw [lp_finset_sum_apply, Finset.sum_eq_single n]
              · exact lp.single_apply_self (E := fun m => Xn m) 2 n _
              · intro m _ hmn
                exact lp.single_apply_ne (E := fun m => Xn m) 2 m _ (Ne.symm hmn)
              · intro h; exact absurd hn h
            rw [hxn_eq]
          · intro n hn
            have hxn_eq : x n = 0 := by
              dsimp only [x]
              rw [lp_finset_sum_apply]
              refine Finset.sum_eq_zero fun m hm => ?_
              have hmn : m ≠ n := fun h => hn (h ▸ hm)
              exact lp.single_apply_ne (E := fun m => Xn m) 2 m _ (Ne.symm hmn)
            simp [hxn_eq]
        have hle : ∑ n ∈ s, ‖‖coordDual φ n‖ • v n‖ ^ 2 ≤ ∑ n ∈ s, ‖coordDual φ n‖ ^ 2 := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_pow]
          have : ‖v n‖ ^ 2 ≤ 1 := by nlinarith [hv1 n, norm_nonneg (v n)]
          nlinarith [sq_nonneg ‖coordDual φ n‖]
        exact Real.le_sqrt_of_sq_le (hxsq ▸ hle)
      have hval : (∑ n ∈ s, ‖coordDual φ n‖ ^ 2) - ε * (∑ n ∈ s, ‖coordDual φ n‖) ≤ φ x := by
        have hφx : φ x = ∑ n ∈ s, ‖coordDual φ n‖ * coordDual φ n (v n) := by
          dsimp only [x]
          rw [map_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          change φ (lp.singleContinuousLinearMap (E := fun m => Xn m) (p := 2) (𝕜 := ℝ) n
            (‖coordDual φ n‖ • v n)) = _
          rw [map_smul, map_smul, smul_eq_mul]
          rfl
        rw [hφx, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun n _ => ?_
        have := hvL n
        nlinarith [norm_nonneg (coordDual φ n)]
      calc (∑ n ∈ s, ‖coordDual φ n‖ ^ 2) - ε * (∑ n ∈ s, ‖coordDual φ n‖) ≤ φ x := hval
        _ ≤ ‖φ x‖ := le_abs_self _
        _ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x
        _ ≤ ‖φ‖ * Real.sqrt (∑ n ∈ s, ‖coordDual φ n‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hxn (norm_nonneg φ)
    have hmain : ∑ n ∈ s, ‖coordDual φ n‖ ^ 2 ≤
        ‖φ‖ * Real.sqrt (∑ n ∈ s, ‖coordDual φ n‖ ^ 2) := by
      by_contra hlt
      push Not at hlt
      set gap := (∑ n ∈ s, ‖coordDual φ n‖ ^ 2) -
        ‖φ‖ * Real.sqrt (∑ n ∈ s, ‖coordDual φ n‖ ^ 2)
      have hgap : 0 < gap := sub_pos.mpr hlt
      have hS_nn : 0 ≤ ∑ n ∈ s, ‖coordDual φ n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hden : 0 < 2 * ((∑ n ∈ s, ‖coordDual φ n‖) + 1) := by linarith
      have h := hge (gap / (2 * ((∑ n ∈ s, ‖coordDual φ n‖) + 1))) (div_pos hgap hden)
      have hmul : gap / (2 * ((∑ n ∈ s, ‖coordDual φ n‖) + 1)) * (∑ n ∈ s, ‖coordDual φ n‖) ≤
          gap / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
        nlinarith
      linarith
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun n _ => sq_nonneg ‖coordDual φ n‖) with h0 | hpos
    · rw [← h0]; exact sq_nonneg ‖φ‖
    · have hsqrt_pos : 0 < Real.sqrt (∑ n ∈ s, ‖coordDual φ n‖ ^ 2) := Real.sqrt_pos.mpr hpos
      have hle_sqrt : Real.sqrt (∑ n ∈ s, ‖coordDual φ n‖ ^ 2) ≤ ‖φ‖ := by
        nlinarith [Real.sq_sqrt hpos.le]
      calc ∑ n ∈ s, ‖coordDual φ n‖ ^ 2 = (Real.sqrt (∑ n ∈ s, ‖coordDual φ n‖ ^ 2)) ^ 2 :=
            (Real.sq_sqrt hpos.le).symm
        _ ≤ ‖φ‖ ^ 2 := pow_le_pow_left₀ hsqrt_pos.le hle_sqrt 2
  have hsum : Summable (fun n : ℕ => ‖coordDual φ n‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hfin_le
  refine ⟨hsum, le_antisymm (hsum.tsum_le_of_sum_le hfin_le) ?_⟩
  have hφ_le : ‖φ‖ ≤ Real.sqrt (∑' n : ℕ, ‖coordDual φ n‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound φ (Real.sqrt_nonneg _) fun x => ?_
    have hhs := lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x
    have hφhs : HasSum (fun n : ℕ => coordDual φ n (x n)) (φ x) :=
      (hhs.map φ.toAddMonoidHom φ.continuous)
    have hnorm_sum : Summable (fun n : ℕ => ‖x n‖ ^ 2) := by
      have h := lp.memℓp x
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at h
      simpa using h
    have hx_norm_sq : ∑' n : ℕ, ‖x n‖ ^ 2 = ‖x‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
      simpa using h.symm
    have hfin_bound : ∀ s : Finset ℕ,
        ‖∑ n ∈ s, coordDual φ n (x n)‖ ≤
          Real.sqrt (∑' n : ℕ, ‖coordDual φ n‖ ^ 2) * ‖x‖ := by
      intro s
      have h1 : ‖∑ n ∈ s, coordDual φ n (x n)‖ ≤ ∑ n ∈ s, ‖coordDual φ n‖ * ‖x n‖ := by
        calc ‖∑ n ∈ s, coordDual φ n (x n)‖
            ≤ ∑ n ∈ s, ‖coordDual φ n (x n)‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ s, ‖coordDual φ n‖ * ‖x n‖ :=
              Finset.sum_le_sum fun n _ => (coordDual φ n).le_opNorm (x n)
      have hcs : (∑ n ∈ s, ‖coordDual φ n‖ * ‖x n‖) ^ 2 ≤
          (∑ n ∈ s, ‖coordDual φ n‖ ^ 2) * (∑ n ∈ s, ‖x n‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq s (fun n => ‖coordDual φ n‖) (fun n => ‖x n‖)
      have hle1 : ∑ n ∈ s, ‖coordDual φ n‖ ^ 2 ≤ ∑' n : ℕ, ‖coordDual φ n‖ ^ 2 :=
        hsum.sum_le_tsum s fun _ _ => sq_nonneg _
      have hle2 : ∑ n ∈ s, ‖x n‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [← hx_norm_sq]
        exact hnorm_sum.sum_le_tsum s fun _ _ => sq_nonneg _
      have h2 : (∑ n ∈ s, ‖coordDual φ n‖ * ‖x n‖) ^ 2 ≤
          (∑' n : ℕ, ‖coordDual φ n‖ ^ 2) * ‖x‖ ^ 2 :=
        le_trans hcs (mul_le_mul hle1 hle2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (tsum_nonneg fun _ => sq_nonneg _))
      have h3 : ∑ n ∈ s, ‖coordDual φ n‖ * ‖x n‖ ≤
          Real.sqrt (∑' n : ℕ, ‖coordDual φ n‖ ^ 2) * ‖x‖ := by
        have hsqrt : Real.sqrt ((∑' n : ℕ, ‖coordDual φ n‖ ^ 2) * ‖x‖ ^ 2) =
            Real.sqrt (∑' n : ℕ, ‖coordDual φ n‖ ^ 2) * ‖x‖ := by
          rw [Real.sqrt_mul (tsum_nonneg fun _ => sq_nonneg _), Real.sqrt_sq (norm_nonneg x)]
        rw [← hsqrt]
        exact Real.le_sqrt_of_sq_le h2
      exact le_trans h1 h3
    exact le_of_tendsto hφhs.norm (Eventually.of_forall hfin_bound)
  calc ‖φ‖ ^ 2 ≤ (Real.sqrt (∑' n : ℕ, ‖coordDual φ n‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg φ) hφ_le 2
    _ = ∑' n : ℕ, ‖coordDual φ n‖ ^ 2 := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)

private lemma strictConvex_dual_XBig {φ ψ : XBig →L[ℝ] ℝ}
    (h1 : ‖φ‖ = 1) (h2 : ‖ψ‖ = 1) (h12 : ‖φ + ψ‖ = 2) : φ = ψ := by
  obtain ⟨hs1, ht1⟩ := coordDual_summable_and_tsum φ
  obtain ⟨hs2, ht2⟩ := coordDual_summable_and_tsum ψ
  obtain ⟨hs12, ht12⟩ := coordDual_summable_and_tsum (φ + ψ)
  have hadd_c : ∀ n, coordDual (φ + ψ) n = coordDual φ n + coordDual ψ n := fun n => by
    ext x
    simp [coordDual]
  simp_rw [hadd_c] at hs12 ht12
  rw [h1, one_pow] at ht1
  rw [h2, one_pow] at ht2
  rw [h12] at ht12
  let D : ℕ → ℝ := fun n => 2 * ‖coordDual φ n‖ ^ 2 + 2 * ‖coordDual ψ n‖ ^ 2 -
    ‖coordDual φ n + coordDual ψ n‖ ^ 2
  have hD_nn : ∀ n, 0 ≤ D n := fun n => by
    have htri : ‖coordDual φ n + coordDual ψ n‖ ^ 2 ≤ (‖coordDual φ n‖ + ‖coordDual ψ n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    dsimp only [D]
    nlinarith [sq_nonneg (‖coordDual φ n‖ - ‖coordDual ψ n‖)]
  have hD_sum : Summable D := ((hs1.mul_left 2).add (hs2.mul_left 2)).sub hs12
  have hD_tsum : ∑' n, D n = 0 := by
    dsimp only [D]
    rw [((hs1.mul_left 2).add (hs2.mul_left 2)).tsum_sub hs12,
      (hs1.mul_left 2).tsum_add (hs2.mul_left 2), tsum_mul_left, tsum_mul_left,
      ht1, ht2, ht12]
    norm_num
  have hD_zero : ∀ n, D n = 0 := by
    intro n
    apply le_antisymm _ (hD_nn n)
    have hle : D n ≤ ∑' m, D m := hD_sum.le_tsum n (fun m _ => hD_nn m)
    linarith
  have hcoord_eq : ∀ n, coordDual φ n = coordDual ψ n := by
    intro n
    have h0 := hD_zero n
    dsimp only [D] at h0
    have htri : ‖coordDual φ n + coordDual ψ n‖ ^ 2 ≤ (‖coordDual φ n‖ + ‖coordDual ψ n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have hnorm_eq : ‖coordDual φ n‖ = ‖coordDual ψ n‖ := by
      nlinarith [sq_nonneg (‖coordDual φ n‖ - ‖coordDual ψ n‖)]
    rcases eq_or_lt_of_le (norm_nonneg (coordDual φ n)) with ha0 | hapos
    · have hφ0 : coordDual φ n = 0 := norm_eq_zero.mp ha0.symm
      have hψ0 : coordDual ψ n = 0 := norm_eq_zero.mp (by linarith)
      rw [hφ0, hψ0]
    · have hsum_norm : ‖coordDual φ n + coordDual ψ n‖ = 2 * ‖coordDual φ n‖ := by
        have hsq : ‖coordDual φ n + coordDual ψ n‖ ^ 2 = (2 * ‖coordDual φ n‖) ^ 2 := by
          nlinarith
        nlinarith [norm_nonneg (coordDual φ n + coordDual ψ n)]
      let c := ‖coordDual φ n‖⁻¹
      have hc : 0 < c := inv_pos.mpr hapos
      have hc_mul : c * ‖coordDual φ n‖ = 1 := inv_mul_cancel₀ hapos.ne'
      have hsc := strictConvex_dual_Xn n (φ₁ := c • coordDual φ n) (φ₂ := c • coordDual ψ n)
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, hc_mul])
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, ← hnorm_eq, hc_mul])
        (by rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_of_pos hc, hsum_norm]; linarith)
      exact smul_right_injective _ hc.ne' hsc
  ext x
  have hhs := lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x
  have h1s : HasSum (fun n => coordDual φ n (x n)) (φ x) :=
    hhs.map φ.toAddMonoidHom φ.continuous
  have h2s : HasSum (fun n => coordDual ψ n (x n)) (ψ x) :=
    hhs.map ψ.toAddMonoidHom ψ.continuous
  simp_rw [hcoord_eq] at h1s
  exact h1s.unique h2s

private lemma not_isomComplCopy_XBig : ¬ IsomComplCopy (XBig →L[ℝ] ℝ) := by
  rintro ⟨T, _, _, _, _⟩
  let s₁ : Set ℝ := Set.Icc (0 : ℝ) (1 / 2)
  let s₂ : Set ℝ := Set.Ioc (1 / 2 : ℝ) 1
  have hs₁_meas : MeasurableSet s₁ := measurableSet_Icc
  have hs₂_meas : MeasurableSet s₂ := measurableSet_Ioc
  have hm₁ : MemLp (s₁.indicator (fun _ => (2 : ℝ))) 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    memLp_indicator_const 1 hs₁_meas (2 : ℝ) (Or.inr (by
      rw [Measure.restrict_apply hs₁_meas]
      have : s₁ ∩ Set.Icc (0 : ℝ) 1 = s₁ := Set.inter_eq_left.mpr fun x hx => ⟨hx.1, by linarith [hx.2]⟩
      rw [this, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top.ne))
  have hm₂ : MemLp (s₂.indicator (fun _ => (2 : ℝ))) 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    memLp_indicator_const 1 hs₂_meas (2 : ℝ) (Or.inr (by
      rw [Measure.restrict_apply hs₂_meas]
      have : s₂ ∩ Set.Icc (0 : ℝ) 1 = s₂ := Set.inter_eq_left.mpr fun x hx => ⟨by linarith [hx.1], hx.2⟩
      rw [this, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top.ne))
  let f₁ : L1unit := hm₁.toLp _
  let f₂ : L1unit := hm₂.toLp _
  have hvol1 : volume.restrict (Set.Icc (0 : ℝ) 1) s₁ = ENNReal.ofReal (1 / 2) := by
    rw [Measure.restrict_apply hs₁_meas]
    have : s₁ ∩ Set.Icc (0 : ℝ) 1 = s₁ := Set.inter_eq_left.mpr fun x hx => ⟨hx.1, by linarith [hx.2]⟩
    rw [this, Real.volume_Icc]; norm_num
  have hvol2 : volume.restrict (Set.Icc (0 : ℝ) 1) s₂ = ENNReal.ofReal (1 / 2) := by
    rw [Measure.restrict_apply hs₂_meas]
    have : s₂ ∩ Set.Icc (0 : ℝ) 1 = s₂ := Set.inter_eq_left.mpr fun x hx => ⟨by linarith [hx.1], hx.2⟩
    rw [this, Real.volume_Ioc]; norm_num
  have hnorm1 : ‖f₁‖ = 1 := by
    rw [L1.norm_eq_integral_norm]
    have hae : (fun x => ‖f₁ x‖) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        s₁.indicator (fun _ => (2 : ℝ)) := by
      filter_upwards [hm₁.coeFn_toLp] with x hx
      rw [hx]
      by_cases h : x ∈ s₁ <;> simp [h]
    rw [integral_congr_ae hae, integral_indicator_const _ hs₁_meas, smul_eq_mul,
      measureReal_def, hvol1, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hnorm2 : ‖f₂‖ = 1 := by
    rw [L1.norm_eq_integral_norm]
    have hae : (fun x => ‖f₂ x‖) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        s₂.indicator (fun _ => (2 : ℝ)) := by
      filter_upwards [hm₂.coeFn_toLp] with x hx
      rw [hx]
      by_cases h : x ∈ s₂ <;> simp [h]
    rw [integral_congr_ae hae, integral_indicator_const _ hs₂_meas, smul_eq_mul,
      measureReal_def, hvol2, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hnorm12 : ‖f₁ + f₂‖ = 2 := by
    rw [L1.norm_eq_integral_norm]
    have hae : (fun x => ‖(f₁ + f₂) x‖) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun _ => (2 : ℝ) := by
      filter_upwards [Lp.coeFn_add f₁ f₂, hm₁.coeFn_toLp, hm₂.coeFn_toLp,
        ae_restrict_mem measurableSet_Icc] with x hadd h1 h2 hx
      simp only [Pi.add_apply] at hadd
      rw [hadd, h1, h2]
      by_cases hle : x ≤ 1 / 2
      · have hs1 : x ∈ s₁ := ⟨hx.1, hle⟩
        have hs2 : x ∉ s₂ := fun h => not_lt.mpr hle h.1
        simp [hs1, hs2]
      · have hs1 : x ∉ s₁ := fun h => hle h.2
        have hs2 : x ∈ s₂ := ⟨lt_of_not_ge hle, hx.2⟩
        simp [hs1, hs2]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, measureReal_def,
      Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have hne : f₁ ≠ f₂ := by
    intro heq
    have hsub : ‖f₁ - f₂‖ = 0 := by rw [heq, sub_self, norm_zero]
    have hsub2 : ‖f₁ - f₂‖ = 2 := by
      rw [L1.norm_eq_integral_norm]
      have hae : (fun x => ‖(f₁ - f₂) x‖) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun _ => (2 : ℝ) := by
        filter_upwards [Lp.coeFn_sub f₁ f₂, hm₁.coeFn_toLp, hm₂.coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with x hsub' h1 h2 hx
        simp only [Pi.sub_apply] at hsub'
        rw [hsub', h1, h2]
        by_cases hle : x ≤ 1 / 2
        · have hs1 : x ∈ s₁ := ⟨hx.1, hle⟩
          have hs2 : x ∉ s₂ := fun h => not_lt.mpr hle h.1
          simp [hs1, hs2]
        · have hs1 : x ∉ s₁ := fun h => hle h.2
          have hs2 : x ∈ s₂ := ⟨lt_of_not_ge hle, hx.2⟩
          simp [hs1, hs2]
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, measureReal_def,
        Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num
    linarith
  have hTeq : T f₁ = T f₂ := strictConvex_dual_XBig
    (by rw [T.norm_map, hnorm1])
    (by rw [T.norm_map, hnorm2])
    (by rw [← map_add, T.norm_map, hnorm12])
  exact hne (T.injective hTeq)

private noncomputable def evalXn (n : ℕ) : XBig →L[ℝ] Xn n :=
  LinearMap.mkContinuous
    { toFun := fun x => x n
      map_add' := fun x y => by simp
      map_smul' := fun r x => by simp }
    1
    (fun x => by
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) x n)

private noncomputable def embedDualXnFun (n : ℕ) (α : Xn n →L[ℝ] ℝ) : XBig →L[ℝ] ℝ :=
  α.comp (evalXn n)

private lemma embedDualXnFun_add (n : ℕ) (α₁ α₂ : Xn n →L[ℝ] ℝ) :
    embedDualXnFun n (α₁ + α₂) = embedDualXnFun n α₁ + embedDualXnFun n α₂ := by
  ext x; simp [embedDualXnFun]

private lemma embedDualXnFun_smul (n : ℕ) (r : ℝ) (α : Xn n →L[ℝ] ℝ) :
    embedDualXnFun n (r • α) = r • embedDualXnFun n α := by
  ext x; simp [embedDualXnFun]

private lemma norm_embedDualXnFun_le (n : ℕ) (α : Xn n →L[ℝ] ℝ) :
    ‖embedDualXnFun n α‖ ≤ ‖α‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg α) fun x => ?_
  have hxn : ‖x n‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) x n
  calc ‖α (x n)‖ ≤ ‖α‖ * ‖x n‖ := α.le_opNorm (x n)
    _ ≤ ‖α‖ * ‖x‖ := mul_le_mul_of_nonneg_left hxn (norm_nonneg α)

private lemma norm_coordDual_le (n : ℕ) (φ : XBig →L[ℝ] ℝ) :
    ‖coordDual φ n‖ ≤ ‖φ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun y => ?_
  calc ‖φ (lp.single (E := fun m => Xn m) 2 n y)‖
      ≤ ‖φ‖ * ‖lp.single (E := fun m => Xn m) 2 n y‖ := φ.le_opNorm _
    _ = ‖φ‖ * ‖y‖ := by rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]

private lemma coordDual_embedDualXnFun (n : ℕ) (α : Xn n →L[ℝ] ℝ) :
    coordDual (embedDualXnFun n α) n = α := by
  ext y
  change α ((lp.single (E := fun m => Xn m) 2 n y) n) = α y
  rw [lp.single_apply_self]

private lemma norm_embedDualXnFun (n : ℕ) (α : Xn n →L[ℝ] ℝ) :
    ‖embedDualXnFun n α‖ = ‖α‖ := by
  apply le_antisymm (norm_embedDualXnFun_le n α)
  have h := norm_coordDual_le n (embedDualXnFun n α)
  rwa [coordDual_embedDualXnFun] at h

private lemma almostComplCopy_of_maps {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) (Tfun : L1unit →ₗ[ℝ] E) (Qfun : E →ₗ[ℝ] L1unit)
    (hQT : ∀ f : L1unit, Qfun (Tfun f) = f)
    (hT : ∀ f : L1unit, ‖f‖ ≤ ‖Tfun f‖ ∧ ‖Tfun f‖ ≤ (1 + ε) * ‖f‖)
    (hQ : ∀ x : E, ‖Qfun x‖ ≤ ‖x‖) :
    AlmostComplCopy E ε := by
  let T : L1unit →L[ℝ] E := Tfun.mkContinuous (1 + ε) fun f => (hT f).2
  let P : E →L[ℝ] E := (Tfun.comp Qfun).mkContinuous (1 + ε) fun x =>
    calc ‖Tfun (Qfun x)‖ ≤ (1 + ε) * ‖Qfun x‖ := (hT (Qfun x)).2
      _ ≤ (1 + ε) * ‖x‖ := mul_le_mul_of_nonneg_left (hQ x) (by linarith)
  refine ⟨T, P, hT, ?_, ?_, ?_⟩
  · intro x
    change Tfun (Qfun (Tfun (Qfun x))) = Tfun (Qfun x)
    rw [hQT]
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨Qfun y, rfl⟩
    · rintro ⟨f, rfl⟩
      exact ⟨T f, by change Tfun (Qfun (Tfun f)) = Tfun f; rw [hQT]⟩
  · exact ContinuousLinearMap.opNorm_le_bound P (by linarith) fun x =>
      calc ‖Tfun (Qfun x)‖ ≤ (1 + ε) * ‖Qfun x‖ := (hT (Qfun x)).2
        _ ≤ (1 + ε) * ‖x‖ := mul_le_mul_of_nonneg_left (hQ x) (by linarith)

private lemma almostComplCopy_XBig (ε : ℝ) (hε : 0 < ε) :
    AlmostComplCopy (XBig →L[ℝ] ℝ) ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let Tfun : L1unit →ₗ[ℝ] (XBig →L[ℝ] ℝ) :=
    { toFun := fun f => embedDualXnFun n (liftDualToXn n (embedL1 f))
      map_add' := fun f₁ f₂ => by
        rw [map_add, liftDualToXn_add, embedDualXnFun_add]
      map_smul' := fun r f => by
        simp only [RingHom.id_apply]
        rw [map_smul, liftDualToXn_smul, embedDualXnFun_smul] }
  let Qfun : (XBig →L[ℝ] ℝ) →ₗ[ℝ] L1unit :=
    { toFun := fun φ => projL1Fun (ΦnInvFun n (coordDual φ n))
      map_add' := fun φ₁ φ₂ => by
        have h1 : coordDual (φ₁ + φ₂) n = coordDual φ₁ n + coordDual φ₂ n := by
          ext y; simp [coordDual]
        rw [h1, ΦnInvFun_add, projL1Fun_add]
      map_smul' := fun r φ => by
        simp only [RingHom.id_apply]
        have h1 : coordDual (r • φ) n = r • coordDual φ n := by
          ext y; simp [coordDual]
        rw [h1, ΦnInvFun_smul, projL1Fun_smul] }
  refine almostComplCopy_of_maps ε hε Tfun Qfun ?_ ?_ ?_
  · intro f
    change projL1Fun (ΦnInvFun n (coordDual (embedDualXnFun n (liftDualToXn n (embedL1 f))) n)) = f
    rw [coordDual_embedDualXnFun, ΦnInvFun_liftDualToXn, projL1Fun_embedL1]
  · intro f
    change ‖f‖ ≤ ‖embedDualXnFun n (liftDualToXn n (embedL1 f))‖ ∧
      ‖embedDualXnFun n (liftDualToXn n (embedL1 f))‖ ≤ (1 + ε) * ‖f‖
    rw [norm_embedDualXnFun]
    obtain ⟨hlo, hhi⟩ := norm_liftDualToXn_bounds n (embedL1 f)
    rw [norm_embedL1] at hlo hhi
    exact ⟨hlo, le_trans hhi (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f))⟩
  · intro φ
    change ‖projL1Fun (ΦnInvFun n (coordDual φ n))‖ ≤ ‖φ‖
    exact le_trans (norm_projL1Fun_le _) (le_trans (norm_ΦnInvFun_le n _) (norm_coordDual_le n φ))

theorem OMA.solution : type_of% @OMA.S_mo_409173.main :=
  ⟨XBig, inferInstance, inferInstance, inferInstance, almostComplCopy_XBig, not_isomComplCopy_XBig⟩
