import OMAStatements.S_mo_314348

open MeasureTheory
open scoped BigOperators

private lemma convexOn_abs_linear {D : Set (ℝ × ℝ)} (hD : Convex ℝ D)
    (a b c : ℝ) : ConvexOn ℝ D (fun p : ℝ × ℝ => |a * p.1 + b * p.2 + c|) := by
  refine ⟨hD, fun x _ y _ t u ht hu htu => ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  have heq : a * (t * x.1 + u * y.1) + b * (t * x.2 + u * y.2) + c =
      t * (a * x.1 + b * x.2 + c) + u * (a * y.1 + b * y.2 + c) := by
    calc a * (t * x.1 + u * y.1) + b * (t * x.2 + u * y.2) + c
        = a * (t * x.1 + u * y.1) + b * (t * x.2 + u * y.2) + (t + u) * c := by rw [htu, one_mul]
      _ = t * (a * x.1 + b * x.2 + c) + u * (a * y.1 + b * y.2 + c) := by ring
  rw [heq]
  calc |t * (a * x.1 + b * x.2 + c) + u * (a * y.1 + b * y.2 + c)|
      ≤ |t * (a * x.1 + b * x.2 + c)| + |u * (a * y.1 + b * y.2 + c)| := abs_add_le _ _
    _ = t * |a * x.1 + b * x.2 + c| + u * |a * y.1 + b * y.2 + c| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg hu]
    _ = t • |a * x.1 + b * x.2 + c| + u • |a * y.1 + b * y.2 + c| := by
        simp [smul_eq_mul]

private lemma convexOn_linear {D : Set (ℝ × ℝ)} (hD : Convex ℝ D)
    (a b : ℝ) : ConvexOn ℝ D (fun p : ℝ × ℝ => a * p.1 + b * p.2) := by
  refine ⟨hD, fun x _ y _ t u _ _ _ => ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  ring_nf
  exact le_rfl

private lemma ae_measure_eq_sum_dirac (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ]
    (hsupp : ∀ᵐ p ∂ρ, p ∈ ({(0, 0), (1, 1), (0, 1), (1, 0)} : Set (ℝ × ℝ))) :
    ρ = (ρ {(0, 0)}) • Measure.dirac (0, 0) + (ρ {(1, 1)}) • Measure.dirac (1, 1) +
        (ρ {(0, 1)}) • Measure.dirac (0, 1) + (ρ {(1, 0)}) • Measure.dirac (1, 0) := by
  classical
  ext s hs
  let C : Finset (ℝ × ℝ) := {(0, 0), (1, 1), (0, 1), (1, 0)}
  have hC_ae : ρ (C : Set (ℝ × ℝ))ᶜ = 0 := by
    rw [ae_iff] at hsupp
    convert hsupp using 2
    ext p
    simp [C]
  have hsplit : ρ s = ρ (s ∩ (C : Set (ℝ × ℝ))) := by
    have h1 := measure_inter_add_sdiff (μ := ρ) s C.measurableSet
    have h2 : ρ (s \ (C : Set (ℝ × ℝ))) = 0 :=
      measure_mono_null (fun _ h => h.2) hC_ae
    rw [← h1, h2, add_zero]
  have hdisj : (s ∩ (C : Set (ℝ × ℝ))) = ⋃ c ∈ (C.filter (· ∈ s) : Finset (ℝ × ℝ)), {c} := by
    ext p
    simp [C, and_comm]
  have h_sum : ρ (s ∩ (C : Set (ℝ × ℝ))) =
      ∑ c ∈ C.filter (· ∈ s), ρ {c} := by
    rw [hdisj, measure_biUnion_finset]
    · intro x _ y _ hxy
      simp [Set.disjoint_singleton, hxy]
    · intro x _
      exact measurableSet_singleton x
  rw [hsplit, h_sum]
  have hneq : (0, 0) ≠ (1, 1) ∧ (0, 0) ≠ (0, 1) ∧ (0, 0) ≠ (1, 0) ∧
      (1, 1) ≠ (0, 1) ∧ (1, 1) ≠ (1, 0) ∧ (0, 1) ≠ (1, 0) := by
    decide
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  rw [Finset.sum_filter]
  have hC_eq : C = insert (0, 0) (insert (1, 1) (insert (0, 1) {(1, 0)})) := rfl
  rw [hC_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp [Set.indicator]
    split_ifs <;> ring
  · simp [hneq.2.2.2.2.2]
  · simp [hneq.2.2.2.1, hneq.2.2.2.2.1]
  · simp [hneq.1, hneq.2.1, hneq.2.2.1]

private lemma integral_sum4_dirac (w0 w1 w2 w3 : ENNReal)
    (hw0 : w0 ≠ ⊤) (hw1 : w1 ≠ ⊤) (hw2 : w2 ≠ ⊤) (hw3 : w3 ≠ ⊤)
    (c0 c1 c2 c3 : ℝ × ℝ) (f : ℝ × ℝ → ℝ) :
    ∫ p, f p ∂(w0 • Measure.dirac c0 + w1 • Measure.dirac c1 +
        (w2 • Measure.dirac c2 + w3 • Measure.dirac c3)) =
      w0.toReal * f c0 + w1.toReal * f c1 + w2.toReal * f c2 + w3.toReal * f c3 := by
  have hi : ∀ (w : ENNReal) (hw : w ≠ ⊤) (c : ℝ × ℝ), Integrable f (w • Measure.dirac c) :=
    fun w hw c => (integrable_dirac (by simp)).smul_measure hw
  have h01 : Integrable f (w0 • Measure.dirac c0 + w1 • Measure.dirac c1) :=
    (hi w0 hw0 c0).add_measure (hi w1 hw1 c1)
  have h23 : Integrable f (w2 • Measure.dirac c2 + w3 • Measure.dirac c3) :=
    (hi w2 hw2 c2).add_measure (hi w3 hw3 c3)
  rw [integral_add_measure h01 h23, integral_add_measure (hi w0 hw0 c0) (hi w1 hw1 c1),
    integral_add_measure (hi w2 hw2 c2) (hi w3 hw3 c3)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314348.main) := by
  intro hmain
  let D : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hD_comp : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hD_conv : Convex ℝ D := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  let c00 : ℝ × ℝ := (0, 0)
  let c11 : ℝ × ℝ := (1, 1)
  let c01 : ℝ × ℝ := (0, 1)
  let c10 : ℝ × ℝ := (1, 0)
  let m1 : Measure (ℝ × ℝ) := Measure.dirac c00 + Measure.dirac c11
  let m2 : Measure (ℝ × ℝ) := Measure.dirac c01 + Measure.dirac c10
  have h_mut : Measure.MutuallySingular m1 m2 := by
    refine ⟨{c01, c10}, (measurableSet_singleton c10).insert c01, ?_, ?_⟩
    · simp [m1, c00, c11, c01, c10]
    · simp [m2]
  let j : JordanDecomposition (ℝ × ℝ) := ⟨m1, m2, h_mut⟩
  let μ : SignedMeasure (ℝ × ℝ) := j.toSignedMeasure
  have hj : μ.toJordanDecomposition = j := JordanDecomposition.toJordanDecomposition_toSignedMeasure j
  have hc00 : c00 ∈ D := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hc11 : c11 ∈ D := ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
  have hc01 : c01 ∈ D := ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
  have hc10 : c10 ∈ D := ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h_bound_μ : OMA.S_mo_314348.Boundary D μ := by
    unfold OMA.S_mo_314348.Boundary OMA.S_mo_314348.Maximal
    rw [hj]
    change (∀ᵐ x ∂(m1 + m2), x ∈ D) ∧ ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ],
      (∀ᵐ x ∂ρ, x ∈ D) →
      (∀ f : ℝ × ℝ → ℝ, ContinuousOn f D → ConvexOn ℝ D f →
        (∫ x, f x ∂(m1 + m2)) ≤ ∫ x, f x ∂ρ) → ρ = m1 + m2
    have hm_supp : ∀ᵐ x ∂(m1 + m2), x ∈ D := by
      rw [ae_iff]
      simp [m1, m2, hc00, hc11, hc01, hc10]
    refine ⟨hm_supp, fun ρ _ hρD hρ_le => ?_⟩
    have hm_eval : ∀ f : ℝ × ℝ → ℝ, ∫ x, f x ∂(m1 + m2) = f c00 + f c11 + f c01 + f c10 := by
      intro f
      simpa [m1, m2] using integral_sum4_dirac 1 1 1 1 (by simp) (by simp) (by simp) (by simp)
        c00 c11 c01 c10 f
    have h_univ : (ρ Set.univ).toReal = 4 := by
      have h1 := hρ_le (fun _ => 1) continuousOn_const (convexOn_const 1 hD_conv)
      have h2 := hρ_le (fun _ => -1) continuousOn_const (convexOn_const (-1) hD_conv)
      rw [hm_eval] at h1 h2
      simp only [integral_const, Measure.real_def, smul_eq_mul, mul_one, mul_neg] at h1 h2
      linarith
    let f_max : ℝ × ℝ → ℝ := fun p => |p.1 - 1 / 2| + |p.2 - 1 / 2|
    have hf_max_cont : Continuous f_max :=
      (continuous_fst.sub continuous_const).abs.add (continuous_snd.sub continuous_const).abs
    have hf_max_conv : ConvexOn ℝ D f_max := by
      have hsum := (convexOn_abs_linear hD_conv 1 0 (-(1 / 2))).add
        (convexOn_abs_linear hD_conv 0 1 (-(1 / 2)))
      refine ⟨hD_conv, fun x hx y hy t u ht hu htu => ?_⟩
      have h := hsum.2 hx hy ht hu htu
      simpa [f_max, sub_eq_add_neg] using h
    have hf_max_int_bd : 4 ≤ ∫ p, f_max p ∂ρ := by
      have h := hρ_le f_max hf_max_cont.continuousOn hf_max_conv
      rw [hm_eval] at h
      have hm4 : f_max c00 + f_max c11 + f_max c01 + f_max c10 = 4 := by
        simp only [f_max, c00, c11, c01, c10]; norm_num
      linarith
    have hf_max_le1 : ∀ᵐ p ∂ρ, f_max p ≤ 1 := by
      refine hρD.mono fun p hp => ?_
      have h1 : |p.1 - 1 / 2| ≤ 1 / 2 := abs_sub_le_iff.mpr ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
      have h2 : |p.2 - 1 / 2| ≤ 1 / 2 := abs_sub_le_iff.mpr ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
      linarith
    have hf_max_int : Integrable f_max ρ := by
      refine Integrable.of_bound hf_max_cont.aestronglyMeasurable 1 ?_
      refine hf_max_le1.mono fun p hp => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact hp
    have h_diff_zero : ∫ p, (1 - f_max p) ∂ρ = 0 := by
      have hsub : ∫ p, (1 - f_max p) ∂ρ = (∫ p, (1 : ℝ) ∂ρ) - ∫ p, f_max p ∂ρ :=
        integral_sub (integrable_const 1) hf_max_int
      have hint1 : ∫ p, (1 : ℝ) ∂ρ = 4 := by
        simpa [Measure.real_def] using h_univ
      have hnn : 0 ≤ ∫ p, (1 - f_max p) ∂ρ :=
        integral_nonneg_of_ae (hf_max_le1.mono fun p hp => sub_nonneg.mpr hp)
      linarith
    have hf_max_ae1 : ∀ᵐ p ∂ρ, 1 - f_max p = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (hf_max_le1.mono fun p hp => sub_nonneg.mpr hp)
        ((integrable_const 1).sub hf_max_int)).mp h_diff_zero
    have hsupp : ∀ᵐ p ∂ρ, p ∈ ({(0, 0), (1, 1), (0, 1), (1, 0)} : Set (ℝ × ℝ)) := by
      refine (hρD.and hf_max_ae1).mono fun p ⟨hpD, hp1⟩ => ?_
      have hfeq : |p.1 - 1 / 2| + |p.2 - 1 / 2| = 1 := by linarith
      have h1 : |p.1 - 1 / 2| ≤ 1 / 2 := abs_sub_le_iff.mpr ⟨by linarith [hpD.1.2], by linarith [hpD.1.1]⟩
      have h2 : |p.2 - 1 / 2| ≤ 1 / 2 := abs_sub_le_iff.mpr ⟨by linarith [hpD.2.2], by linarith [hpD.2.1]⟩
      have hx : p.1 = 0 ∨ p.1 = 1 := by
        have : |p.1 - 1 / 2| = 1 / 2 := by linarith
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp this with h | h
        · right; linarith
        · left; linarith
      have hy : p.2 = 0 ∨ p.2 = 1 := by
        have : |p.2 - 1 / 2| = 1 / 2 := by linarith
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp this with h | h
        · right; linarith
        · left; linarith
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
        simp [Prod.ext_iff, h1, h2]
    have hρ_eq : ρ = (ρ {c00}) • Measure.dirac c00 + (ρ {c11}) • Measure.dirac c11 +
        (ρ {c01}) • Measure.dirac c01 + (ρ {c10}) • Measure.dirac c10 :=
      ae_measure_eq_sum_dirac ρ hsupp
    have hρ_eval : ∀ f : ℝ × ℝ → ℝ, ∫ p, f p ∂ρ =
        (ρ {c00}).toReal * f c00 + (ρ {c11}).toReal * f c11 +
        (ρ {c01}).toReal * f c01 + (ρ {c10}).toReal * f c10 := by
      intro f
      conv_lhs => rw [hρ_eq]
      rw [add_assoc ((ρ {c00}) • Measure.dirac c00 + (ρ {c11}) • Measure.dirac c11)]
      exact integral_sum4_dirac (ρ {c00}) (ρ {c11}) (ρ {c01}) (ρ {c10})
        (measure_ne_top ρ _) (measure_ne_top ρ _) (measure_ne_top ρ _) (measure_ne_top ρ _)
        c00 c11 c01 c10 f
    have hx_le := hρ_le (fun p => p.1) continuous_fst.continuousOn
      (by convert convexOn_linear hD_conv 1 0 using 2; simp)
    have hnx_le := hρ_le (fun p => -p.1) continuous_fst.neg.continuousOn
      (by convert convexOn_linear hD_conv (-1) 0 using 2; simp)
    have hy_le := hρ_le (fun p => p.2) continuous_snd.continuousOn
      (by convert convexOn_linear hD_conv 0 1 using 2; simp)
    have hny_le := hρ_le (fun p => -p.2) continuous_snd.neg.continuousOn
      (by convert convexOn_linear hD_conv 0 (-1) using 2; simp)
    have h1_eq := hρ_le (fun _ => 1) continuousOn_const (convexOn_const 1 hD_conv)
    have h1_neg := hρ_le (fun _ => -1) continuousOn_const (convexOn_const (-1) hD_conv)
    have hdiag1 := hρ_le (fun p => |p.1 + p.2 - 1|)
      ((continuous_fst.add continuous_snd).sub continuous_const).abs.continuousOn
      (by convert convexOn_abs_linear hD_conv 1 1 (-1) using 2; ring)
    have hdiag2 := hρ_le (fun p => |p.1 - p.2|)
      (continuous_fst.sub continuous_snd).abs.continuousOn
      (by convert convexOn_abs_linear hD_conv 1 (-1) 0 using 2; ring)
    rw [hm_eval, hρ_eval] at hx_le hnx_le hy_le hny_le h1_eq h1_neg hdiag1 hdiag2
    simp only [c00, c11, c01, c10] at hx_le hnx_le hy_le hny_le h1_eq h1_neg hdiag1 hdiag2
    norm_num at hx_le hnx_le hy_le hny_le h1_eq h1_neg hdiag1 hdiag2
    have hw00 : (ρ {c00}).toReal = 1 := by linarith
    have hw11 : (ρ {c11}).toReal = 1 := by linarith
    have hw01 : (ρ {c01}).toReal = 1 := by linarith
    have hw10 : (ρ {c10}).toReal = 1 := by linarith
    have h_to_one : ∀ s, (ρ s).toReal = 1 → ρ s = 1 := fun s hs => by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ρ s), hs, ENNReal.ofReal_one]
    rw [hρ_eq, h_to_one _ hw00, h_to_one _ hw11, h_to_one _ hw01, h_to_one _ hw10]
    simp only [one_smul, m1, m2]
    abel
  have h_bound_0 : OMA.S_mo_314348.Boundary D (0 : SignedMeasure (ℝ × ℝ)) := by
    unfold OMA.S_mo_314348.Boundary OMA.S_mo_314348.Maximal
    rw [SignedMeasure.toJordanDecomposition_zero]
    have h0p : (0 : JordanDecomposition (ℝ × ℝ)).posPart = 0 := rfl
    have h0n : (0 : JordanDecomposition (ℝ × ℝ)).negPart = 0 := rfl
    rw [h0p, h0n, add_zero]
    refine ⟨by simp, fun ρ _ _ hρ_le => ?_⟩
    have hneg := hρ_le (fun _ => -1) continuousOn_const (convexOn_const (-1) hD_conv)
    simp [Measure.real_def] at hneg
    have h0 : (ρ Set.univ).toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
    rw [ENNReal.toReal_eq_zero_iff] at h0
    rcases h0 with h0 | htop
    · exact Measure.measure_univ_eq_zero.mp h0
    · exact absurd htop (measure_ne_top ρ Set.univ)
  have h_eval_eq : ∀ f : ℝ × ℝ → ℝ, ContinuousOn f D → OMA.S_mo_314348.AffineOn D f →
      OMA.S_mo_314348.Evaluation μ f = OMA.S_mo_314348.Evaluation (0 : SignedMeasure (ℝ × ℝ)) f := by
    intro f _ hf_aff
    unfold OMA.S_mo_314348.Evaluation
    rw [hj, SignedMeasure.toJordanDecomposition_zero]
    have h0p : (0 : JordanDecomposition (ℝ × ℝ)).posPart = 0 := rfl
    have h0n : (0 : JordanDecomposition (ℝ × ℝ)).negPart = 0 := rfl
    rw [h0p, h0n]
    have hi : ∀ x : ℝ × ℝ, Integrable f (Measure.dirac x) := fun _ => integrable_dirac (by simp)
    change (∫ x, f x ∂m1) - (∫ x, f x ∂m2) =
      (∫ x, f x ∂(0 : Measure (ℝ × ℝ))) - (∫ x, f x ∂(0 : Measure (ℝ × ℝ)))
    simp only [m1, m2, integral_zero_measure, sub_self,
      integral_add_measure (hi c00) (hi c11), integral_add_measure (hi c01) (hi c10),
      integral_dirac]
    have hmid1 := hf_aff c00 hc00 c11 hc11 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hmid2 := hf_aff c01 hc01 c10 hc10 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hpt : ((1 / 2 : ℝ) • c00 + (1 / 2 : ℝ) • c11) = (1 / 2 : ℝ) • c01 + (1 / 2 : ℝ) • c10 := by
      ext <;> simp [c00, c11, c01, c10] <;> norm_num
    rw [hpt] at hmid1
    linarith
  have h_eq := hmain (ℝ × ℝ) D hD_comp hD_conv μ 0 h_bound_μ h_bound_0 h_eval_eq
  have hm1_eq : m1 = 0 := by
    have h1 := congrArg (fun s : SignedMeasure (ℝ × ℝ) => s.toJordanDecomposition.posPart) h_eq
    rw [hj, SignedMeasure.toJordanDecomposition_zero] at h1
    exact h1
  have h00 := congrArg (fun ρ : Measure (ℝ × ℝ) => ρ {c00}) hm1_eq
  simp [m1, c00, c11] at h00
