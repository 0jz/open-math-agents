import OMAStatements.S_mo_456991
import Mathlib

namespace OMA.S_mo_456991

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

private lemma measure_eq_of_toSignedMeasure_eq {X : Type} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ.toSignedMeasure = ν.toSignedMeasure) : μ = ν := by
  ext s hs
  have hsEq : μ.toSignedMeasure s = ν.toSignedMeasure s := congrArg (fun m : SignedMeasure X => m s) h
  rw [Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_apply_measurable hs] at hsEq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (measure_ne_top ν s)).1 hsEq

private lemma totalVariation_sub_le {X : Type} [MeasurableSpace X] (μ ν : SignedMeasure X) :
    (μ - ν).totalVariation ≤ μ.totalVariation + ν.totalVariation := by
  rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
    SignedMeasure.totalVariation_eq_variation]
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro s _
  calc ‖(μ - ν) s‖ₑ = ‖μ s - ν s‖ₑ := rfl
    _ ≤ ‖μ s‖ₑ + ‖ν s‖ₑ := enorm_sub_le
    _ ≤ μ.variation s + ν.variation s :=
        add_le_add
          (by rw [← SignedMeasure.totalVariation_eq_variation]; exact SignedMeasure.enorm_le_totalVariation μ s)
          (by rw [← SignedMeasure.totalVariation_eq_variation]; exact SignedMeasure.enorm_le_totalVariation ν s)
    _ = (μ.variation + ν.variation) s := rfl

private lemma integrable_sub_of_mem_M {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {x₀ : X} {μ ν : SignedMeasure X} (hμ : μ ∈ M x₀) (hν : ν ∈ M x₀)
    {f : X → ℝ} (hf_lip : LipschitzWith 1 f) (hf0 : f x₀ = 0) :
    Integrable f (μ - ν).toJordanDecomposition.posPart ∧
      Integrable f (μ - ν).toJordanDecomposition.negPart := by
  have hbound : ∀ x : X, ‖f x‖ₑ ≤ ENNReal.ofReal (dist x x₀) := by
    intro x
    have h1 : dist (f x) (f x₀) ≤ dist x x₀ := by
      simpa using hf_lip.dist_le_mul x x₀
    rw [hf0, Real.dist_eq, sub_zero] at h1
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal h1
  have hlint : ∫⁻ x, ‖f x‖ₑ ∂(μ - ν).totalVariation < ⊤ := by
    calc ∫⁻ x, ‖f x‖ₑ ∂(μ - ν).totalVariation
        ≤ ∫⁻ x, ENNReal.ofReal (dist x x₀) ∂(μ - ν).totalVariation := lintegral_mono hbound
      _ ≤ ∫⁻ x, ENNReal.ofReal (dist x x₀) ∂(μ.totalVariation + ν.totalVariation) :=
          lintegral_mono' (totalVariation_sub_le μ ν) le_rfl
      _ = (∫⁻ x, ENNReal.ofReal (dist x x₀) ∂μ.totalVariation) +
            (∫⁻ x, ENNReal.ofReal (dist x x₀) ∂ν.totalVariation) :=
          lintegral_add_measure _ _ _
      _ ≤ 1 + 1 := add_le_add hμ.2.2.2 hν.2.2.2
      _ < ⊤ := by norm_num
  have hint_tv : Integrable f (μ - ν).totalVariation := ⟨hf_lip.continuous.aestronglyMeasurable, hlint⟩
  have htv : (μ - ν).totalVariation =
      (μ - ν).toJordanDecomposition.posPart + (μ - ν).toJordanDecomposition.negPart := rfl
  rw [htv] at hint_tv
  exact ⟨hint_tv.left_of_add_measure, hint_tv.right_of_add_measure⟩

private lemma sInt_sub_triangle {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {x₀ : X} {u v μ : SignedMeasure X} (hu : u ∈ M x₀) (hv : v ∈ M x₀) (hμ : μ ∈ M x₀)
    {f : X → ℝ} (hf_lip : LipschitzWith 1 f) (hf0 : f x₀ = 0) :
    sInt (u - v) f = sInt (u - μ) f + sInt (v - μ) (-f) := by
  have h_uv := integrable_sub_of_mem_M hu hv hf_lip hf0
  have h_uμ := integrable_sub_of_mem_M hu hμ hf_lip hf0
  have h_vμ := integrable_sub_of_mem_M hv hμ hf_lip hf0
  have hmeas_eq :
      (u - v).toJordanDecomposition.posPart +
        (u - μ).toJordanDecomposition.negPart +
        (v - μ).toJordanDecomposition.posPart =
      (u - v).toJordanDecomposition.negPart +
        (u - μ).toJordanDecomposition.posPart +
        (v - μ).toJordanDecomposition.negPart := by
    apply measure_eq_of_toSignedMeasure_eq
    simp only [Measure.toSignedMeasure_add]
    have h1 : (u - v).toJordanDecomposition.posPart.toSignedMeasure -
        (u - v).toJordanDecomposition.negPart.toSignedMeasure = u - v :=
      SignedMeasure.toSignedMeasure_toJordanDecomposition (u - v)
    have h2 : (u - μ).toJordanDecomposition.posPart.toSignedMeasure -
        (u - μ).toJordanDecomposition.negPart.toSignedMeasure = u - μ :=
      SignedMeasure.toSignedMeasure_toJordanDecomposition (u - μ)
    have h3 : (v - μ).toJordanDecomposition.posPart.toSignedMeasure -
        (v - μ).toJordanDecomposition.negPart.toSignedMeasure = v - μ :=
      SignedMeasure.toSignedMeasure_toJordanDecomposition (v - μ)
    have hdiff : ((u - v).toJordanDecomposition.posPart.toSignedMeasure +
        (u - μ).toJordanDecomposition.negPart.toSignedMeasure +
        (v - μ).toJordanDecomposition.posPart.toSignedMeasure) -
      ((u - v).toJordanDecomposition.negPart.toSignedMeasure +
        (u - μ).toJordanDecomposition.posPart.toSignedMeasure +
        (v - μ).toJordanDecomposition.negPart.toSignedMeasure) = 0 := by
      calc _ = ((u - v).toJordanDecomposition.posPart.toSignedMeasure -
              (u - v).toJordanDecomposition.negPart.toSignedMeasure) -
            ((u - μ).toJordanDecomposition.posPart.toSignedMeasure -
              (u - μ).toJordanDecomposition.negPart.toSignedMeasure) +
            ((v - μ).toJordanDecomposition.posPart.toSignedMeasure -
              (v - μ).toJordanDecomposition.negPart.toSignedMeasure) := by abel
        _ = (u - v) - (u - μ) + (v - μ) := by rw [h1, h2, h3]
        _ = 0 := by abel
    exact sub_eq_zero.1 hdiff
  have hint_eq := congrArg (fun m : Measure X => ∫ x, f x ∂m) hmeas_eq
  rw [integral_add_measure (h_uv.1.add_measure h_uμ.2) h_vμ.1,
      integral_add_measure h_uv.1 h_uμ.2,
      integral_add_measure (h_uv.2.add_measure h_uμ.1) h_vμ.2,
      integral_add_measure h_uv.2 h_uμ.1] at hint_eq
  unfold sInt
  have hneg1 : ∫ x, (-f) x ∂(v - μ).toJordanDecomposition.posPart =
      -∫ x, f x ∂(v - μ).toJordanDecomposition.posPart := integral_neg f
  have hneg2 : ∫ x, (-f) x ∂(v - μ).toJordanDecomposition.negPart =
      -∫ x, f x ∂(v - μ).toJordanDecomposition.negPart := integral_neg f
  rw [hneg1, hneg2]
  linarith

private lemma two_dirac_innerRegular {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (a b : X) (c : ℝ≥0) :
    ((c : ℝ≥0∞) • Measure.dirac a + (c : ℝ≥0∞) • Measure.dirac b).InnerRegular := by
  refine ⟨fun s hs r hr => ?_⟩
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · refine ⟨{a, b}, ?_, isCompact_singleton.union isCompact_singleton, ?_⟩
    · intro x hx
      rcases hx with rfl | rfl <;> assumption
    · have hmeas : MeasurableSet ({a, b} : Set X) := (measurableSet_singleton a).union (measurableSet_singleton b)
      simpa [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs,
        Measure.dirac_apply' _ hmeas, ha, hb] using hr
  · refine ⟨{a}, Set.singleton_subset_iff.2 ha, isCompact_singleton, ?_⟩
    have hba : b ∉ ({a} : Set X) := by
      intro h; exact hb (Set.mem_singleton_iff.1 h ▸ ha)
    simpa [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (measurableSet_singleton a), ha, hb, hba] using hr
  · refine ⟨{b}, Set.singleton_subset_iff.2 hb, isCompact_singleton, ?_⟩
    have hab : a ∉ ({b} : Set X) := by
      intro h; exact ha (Set.mem_singleton_iff.1 h ▸ hb)
    simpa [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (measurableSet_singleton b), ha, hb, hab] using hr
  · simp [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs, ha, hb] at hr

private noncomputable def twoPointSM {X : Type} [MeasurableSpace X] (c : ℝ≥0) (a b : X) :
    SignedMeasure X :=
  have _ : IsFiniteMeasure ((c : ℝ≥0∞) • Measure.dirac a) := ⟨by simp⟩
  have _ : IsFiniteMeasure ((c : ℝ≥0∞) • Measure.dirac b) := ⟨by simp⟩
  ((c : ℝ≥0∞) • Measure.dirac a).toSignedMeasure - ((c : ℝ≥0∞) • Measure.dirac b).toSignedMeasure

private lemma twoPointSM_jordan {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (c : ℝ≥0) {a b : X} (hab : a ≠ b) :
    (twoPointSM c a b).toJordanDecomposition.posPart = (c : ℝ≥0∞) • Measure.dirac a ∧
      (twoPointSM c a b).toJordanDecomposition.negPart = (c : ℝ≥0∞) • Measure.dirac b := by
  have _ : IsFiniteMeasure ((c : ℝ≥0∞) • Measure.dirac a) := ⟨by simp⟩
  have _ : IsFiniteMeasure ((c : ℝ≥0∞) • Measure.dirac b) := ⟨by simp⟩
  have hmut : ((c : ℝ≥0∞) • Measure.dirac a).MutuallySingular ((c : ℝ≥0∞) • Measure.dirac b) := by
    refine ⟨{b}, measurableSet_singleton b, ?_, ?_⟩
    · simp [Measure.dirac_apply' _ (measurableSet_singleton b), hab]
    · simp [Measure.dirac_apply' _ (measurableSet_singleton b).compl]
  let jd : JordanDecomposition X :=
    { posPart := (c : ℝ≥0∞) • Measure.dirac a
      negPart := (c : ℝ≥0∞) • Measure.dirac b
      mutuallySingular := hmut }
  have hjd : (twoPointSM c a b).toJordanDecomposition = jd := by
    apply JordanDecomposition.toSignedMeasure_injective
    rw [SignedMeasure.toSignedMeasure_toJordanDecomposition]
    rfl
  rw [hjd]
  exact ⟨rfl, rfl⟩

private lemma twoPointSM_mem_M {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {x₀ : X} (c : ℝ≥0) {a : X} (ha : a ≠ x₀)
    (hc1 : (2 : ℝ≥0∞) * (c : ℝ≥0∞) ≤ 1)
    (hc2 : (c : ℝ≥0∞) * ENNReal.ofReal (dist a x₀) ≤ 1) :
    twoPointSM c a x₀ ∈ M x₀ := by
  obtain ⟨hpos, hneg⟩ := twoPointSM_jordan c ha
  have htv : (twoPointSM c a x₀).totalVariation =
      (c : ℝ≥0∞) • Measure.dirac a + (c : ℝ≥0∞) • Measure.dirac x₀ := by
    change (twoPointSM c a x₀).toJordanDecomposition.posPart +
      (twoPointSM c a x₀).toJordanDecomposition.negPart = _
    rw [hpos, hneg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htv]
    exact two_dirac_innerRegular a x₀ c
  · unfold twoPointSM
    simp
  · rw [htv]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rwa [← two_mul]
  · rw [htv, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop)]
    simpa [dist_self] using hc2

private lemma sInt_twoPointSM_sub {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {x₀ a b : X} (ha : a ≠ x₀) (hb : b ≠ x₀) (ca cb : ℝ≥0)
    (hca1 : (2 : ℝ≥0∞) * (ca : ℝ≥0∞) ≤ 1) (hca2 : (ca : ℝ≥0∞) * ENNReal.ofReal (dist a x₀) ≤ 1)
    (hcb1 : (2 : ℝ≥0∞) * (cb : ℝ≥0∞) ≤ 1) (hcb2 : (cb : ℝ≥0∞) * ENNReal.ofReal (dist b x₀) ≤ 1)
    {f : X → ℝ} (hf_lip : LipschitzWith 1 f) (hf0 : f x₀ = 0) :
    sInt (twoPointSM ca a x₀ - twoPointSM cb b x₀) f = (ca : ℝ) * f a - (cb : ℝ) * f b := by
  have hu : twoPointSM ca a x₀ ∈ M x₀ := twoPointSM_mem_M ca ha hca1 hca2
  have hv : twoPointSM cb b x₀ ∈ M x₀ := twoPointSM_mem_M cb hb hcb1 hcb2
  have hzero : (0 : SignedMeasure X) ∈ M x₀ := by
    have h0 : (0 : SignedMeasure X).totalVariation = 0 := by
      rw [SignedMeasure.totalVariation_eq_variation]; simp
    refine ⟨?_, by simp, by simp [h0], by simp [h0]⟩
    rw [h0]
    exact ⟨fun _ _ r hr => by simp at hr⟩
  have htri := sInt_sub_triangle hu hv hzero hf_lip hf0
  simp only [sub_zero] at htri
  rw [htri]
  obtain ⟨hpos_a, hneg_a⟩ := twoPointSM_jordan ca ha
  obtain ⟨hpos_b, hneg_b⟩ := twoPointSM_jordan cb hb
  unfold sInt
  rw [hpos_a, hneg_a, hpos_b, hneg_b]
  simp only [integral_smul_measure, ENNReal.coe_toReal, integral_dirac, hf0, Pi.neg_apply,
    smul_eq_mul, mul_zero, sub_zero, mul_neg]
  ring

private lemma not_KRCompact_real : ¬ KRCompact ℝ (0 : ℝ) := by
  intro hcomp
  let c : ℕ → ℝ≥0 := fun n => ⟨1 / (2 * ((n : ℝ) + 1)), by positivity⟩
  have hc_coe : ∀ n : ℕ, (c n : ℝ) = 1 / (2 * ((n : ℝ) + 1)) := fun _ => rfl
  let u : ℕ → SignedMeasure ℝ := fun n => twoPointSM (c n) ((n : ℝ) + 1) 0
  have hbound_c : ∀ m : ℕ, (2 : ℝ≥0∞) * (c m : ℝ≥0∞) ≤ 1 ∧
      (c m : ℝ≥0∞) * ENNReal.ofReal (dist ((m : ℝ) + 1) (0 : ℝ)) ≤ 1 := by
    intro m
    refine ⟨?_, ?_⟩
    · have hreal : (2 : ℝ) * (c m : ℝ) ≤ 1 := by
        rw [hc_coe]
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        field_simp
        linarith
      exact_mod_cast (show (2 : ℝ≥0) * c m ≤ 1 from hreal)
    · have hdist : dist ((m : ℝ) + 1) (0 : ℝ) = (m : ℝ) + 1 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      rw [hdist]
      have hreal : (c m : ℝ) * ((m : ℝ) + 1) = 1 / 2 := by
        rw [hc_coe]
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        field_simp
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), hreal]
      norm_num
  have hu : ∀ n : ℕ, u n ∈ M (0 : ℝ) := fun n =>
    twoPointSM_mem_M (c n) (by positivity) (hbound_c n).1 (hbound_c n).2
  obtain ⟨μ, hμ, φ, hφ_mono, hφ_tend⟩ := hcomp u hu
  have h_small : ∀ᶠ k in atTop, KR (0 : ℝ) (u (φ k) - μ) < ((1 / 16 : ℝ) : EReal) := by
    have hlt : (0 : EReal) < ((1 / 16 : ℝ) : EReal) := by
      exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 16)
    exact hφ_tend.eventually (Iio_mem_nhds hlt)
  rw [Filter.eventually_atTop] at h_small
  obtain ⟨N, hN⟩ := h_small
  let k1 : ℕ := N
  let k2 : ℕ := max N (2 * φ k1 + 3)
  have hk1 : KR (0 : ℝ) (u (φ k1) - μ) < ((1 / 16 : ℝ) : EReal) := hN k1 le_rfl
  have hk2 : KR (0 : ℝ) (u (φ k2) - μ) < ((1 / 16 : ℝ) : EReal) := hN k2 (le_max_left _ _)
  have hφ_ge : 2 * φ k1 + 3 ≤ φ k2 := le_trans (le_max_right N (2 * φ k1 + 3)) (hφ_mono.id_le k2)
  let f : ℝ → ℝ := fun x => max 0 (x - ((φ k1 : ℝ) + 1))
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, f]
    have h1 := le_abs_self (x - y)
    have h2 := neg_le_abs (x - y)
    rw [abs_le]
    rcases le_total 0 (x - ((φ k1 : ℝ) + 1)) with hx | hx <;>
      rcases le_total 0 (y - ((φ k1 : ℝ) + 1)) with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]; constructor <;> linarith
    · rw [max_eq_right hx, max_eq_left hy]; constructor <;> linarith
    · rw [max_eq_left hx, max_eq_right hy]; constructor <;> linarith
    · rw [max_eq_left hx, max_eq_left hy]; constructor <;> linarith
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    apply max_eq_left
    linarith
  have hfneg_lip : LipschitzWith 1 (-f) := hf_lip.neg
  have hfneg0 : (-f) 0 = 0 := by simp [hf0]
  have h1 : ((sInt (u (φ k2) - μ) f : ℝ) : EReal) ≤ KR (0 : ℝ) (u (φ k2) - μ) :=
    le_iSup (fun g : {g : ℝ → ℝ // LipschitzWith 1 g ∧ g 0 = 0} =>
      ((sInt (u (φ k2) - μ) g.1 : ℝ) : EReal)) ⟨f, hf_lip, hf0⟩
  have h2 : ((sInt (u (φ k1) - μ) (-f) : ℝ) : EReal) ≤ KR (0 : ℝ) (u (φ k1) - μ) :=
    le_iSup (fun g : {g : ℝ → ℝ // LipschitzWith 1 g ∧ g 0 = 0} =>
      ((sInt (u (φ k1) - μ) g.1 : ℝ) : EReal)) ⟨-f, hfneg_lip, hfneg0⟩
  have h1R : sInt (u (φ k2) - μ) f < 1 / 16 := by exact_mod_cast (lt_of_le_of_lt h1 hk2)
  have h2R : sInt (u (φ k1) - μ) (-f) < 1 / 16 := by exact_mod_cast (lt_of_le_of_lt h2 hk1)
  have htri : sInt (u (φ k2) - u (φ k1)) f =
      sInt (u (φ k2) - μ) f + sInt (u (φ k1) - μ) (-f) :=
    sInt_sub_triangle (hu (φ k2)) (hu (φ k1)) hμ hf_lip hf0
  have hval : sInt (u (φ k2) - u (φ k1)) f =
      (c (φ k2) : ℝ) * f ((φ k2 : ℝ) + 1) - (c (φ k1) : ℝ) * f ((φ k1 : ℝ) + 1) :=
    sInt_twoPointSM_sub (by positivity) (by positivity) (c (φ k2)) (c (φ k1))
      (hbound_c (φ k2)).1 (hbound_c (φ k2)).2 (hbound_c (φ k1)).1 (hbound_c (φ k1)).2 hf_lip hf0
  have hf_k1 : f ((φ k1 : ℝ) + 1) = 0 := by simp [f]
  have hf_k2 : f ((φ k2 : ℝ) + 1) = (φ k2 : ℝ) - (φ k1 : ℝ) := by
    dsimp only [f]
    have hle : (φ k1 : ℝ) ≤ (φ k2 : ℝ) := by exact_mod_cast (by omega : φ k1 ≤ φ k2)
    rw [max_eq_right (by linarith)]
    ring
  rw [hf_k1, hf_k2, mul_zero, sub_zero] at hval
  have hlower : 1 / 4 ≤ (c (φ k2) : ℝ) * ((φ k2 : ℝ) - (φ k1 : ℝ)) := by
    rw [hc_coe]
    have hgeR : 2 * (φ k1 : ℝ) + 3 ≤ (φ k2 : ℝ) := by exact_mod_cast hφ_ge
    have hpos : (0 : ℝ) < 2 * ((φ k2 : ℝ) + 1) := by positivity
    rw [one_div_mul_eq_div, le_div_iff₀ hpos]
    linarith
  linarith

private abbrev BSpace : Type := BoundedContinuousFunction ℕ ℝ

private lemma not_KRCompact_ball [MeasurableSpace BSpace] [BorelSpace BSpace] :
    ¬ KRCompact (Metric.closedBall (0 : BSpace) 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := by
  intro hcomp
  let e : ℕ → Metric.closedBall (0 : BSpace) 1 := fun n =>
    ⟨BoundedContinuousFunction.mkOfBound
        ⟨fun m : ℕ => if m = n then (1 : ℝ) else 0, continuous_of_discreteTopology⟩
        1 (fun x y => by
          change dist (if x = n then (1 : ℝ) else 0) (if y = n then (1 : ℝ) else 0) ≤ 1
          split_ifs <;> norm_num),
      by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (BoundedContinuousFunction.norm_le zero_le_one).2 fun m => by
          change ‖if m = n then (1 : ℝ) else 0‖ ≤ 1
          split_ifs <;> norm_num⟩
  let x0 : Metric.closedBall (0 : BSpace) 1 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have he_ne : ∀ n : ℕ, e n ≠ x0 := by
    intro n hEq
    have hv := congrArg (fun p : Metric.closedBall (0 : BSpace) 1 => p.1 n) hEq
    change (if n = n then (1 : ℝ) else 0) = 0 at hv
    simp at hv
  let c : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  let u : ℕ → SignedMeasure (Metric.closedBall (0 : BSpace) 1) := fun n => twoPointSM c (e n) x0
  have hc1 : (2 : ℝ≥0∞) * (c : ℝ≥0∞) ≤ 1 := by
    have : (2 : ℝ≥0) * c = 1 := by
      apply NNReal.eq
      change (2 : ℝ) * (1 / 2 : ℝ) = 1
      norm_num
    exact_mod_cast this.le
  have hc2 : ∀ n : ℕ, (c : ℝ≥0∞) * ENNReal.ofReal (dist (e n) x0) ≤ 1 := by
    intro n
    have hd : dist (e n) x0 ≤ 1 := Metric.mem_closedBall.1 (e n).2
    calc (c : ℝ≥0∞) * ENNReal.ofReal (dist (e n) x0)
        ≤ (c : ℝ≥0∞) * ENNReal.ofReal 1 := by gcongr
      _ = (c : ℝ≥0∞) := by simp
      _ ≤ 1 := by exact_mod_cast (show c ≤ 1 by change (1 / 2 : ℝ) ≤ 1; norm_num)
  have hu : ∀ n : ℕ, u n ∈ M x0 := fun n => twoPointSM_mem_M c (he_ne n) hc1 (hc2 n)
  obtain ⟨μ, hμ, φ, hφ_mono, hφ_tend⟩ := hcomp u hu
  have h_small : ∀ᶠ k in atTop, KR x0 (u (φ k) - μ) < ((1 / 8 : ℝ) : EReal) := by
    have hlt : (0 : EReal) < ((1 / 8 : ℝ) : EReal) := by
      exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 8)
    exact hφ_tend.eventually (Iio_mem_nhds hlt)
  rw [Filter.eventually_atTop] at h_small
  obtain ⟨N, hN⟩ := h_small
  let k1 : ℕ := N
  let k2 : ℕ := N + 1
  have hk1 : KR x0 (u (φ k1) - μ) < ((1 / 8 : ℝ) : EReal) := hN k1 le_rfl
  have hk2 : KR x0 (u (φ k2) - μ) < ((1 / 8 : ℝ) : EReal) := hN k2 (Nat.le_succ N)
  have hφ_ne : φ k1 ≠ φ k2 := ne_of_lt (hφ_mono (Nat.lt_succ_self N))
  let f : Metric.closedBall (0 : BSpace) 1 → ℝ := fun p => p.1 (φ k2)
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simp only [NNReal.coe_one, one_mul, f]
    exact BoundedContinuousFunction.dist_coe_le_dist (φ k2)
  have hf0 : f x0 = 0 := rfl
  have hfneg_lip : LipschitzWith 1 (-f) := hf_lip.neg
  have hfneg0 : (-f) x0 = 0 := by simp [hf0]
  have h1 : ((sInt (u (φ k2) - μ) f : ℝ) : EReal) ≤ KR x0 (u (φ k2) - μ) :=
    le_iSup (fun g : {g : Metric.closedBall (0 : BSpace) 1 → ℝ // LipschitzWith 1 g ∧ g x0 = 0} =>
      ((sInt (u (φ k2) - μ) g.1 : ℝ) : EReal)) ⟨f, hf_lip, hf0⟩
  have h2 : ((sInt (u (φ k1) - μ) (-f) : ℝ) : EReal) ≤ KR x0 (u (φ k1) - μ) :=
    le_iSup (fun g : {g : Metric.closedBall (0 : BSpace) 1 → ℝ // LipschitzWith 1 g ∧ g x0 = 0} =>
      ((sInt (u (φ k1) - μ) g.1 : ℝ) : EReal)) ⟨-f, hfneg_lip, hfneg0⟩
  have h1R : sInt (u (φ k2) - μ) f < 1 / 8 := by exact_mod_cast (lt_of_le_of_lt h1 hk2)
  have h2R : sInt (u (φ k1) - μ) (-f) < 1 / 8 := by exact_mod_cast (lt_of_le_of_lt h2 hk1)
  have htri : sInt (u (φ k2) - u (φ k1)) f =
      sInt (u (φ k2) - μ) f + sInt (u (φ k1) - μ) (-f) :=
    sInt_sub_triangle (hu (φ k2)) (hu (φ k1)) hμ hf_lip hf0
  have hval : sInt (u (φ k2) - u (φ k1)) f = (c : ℝ) * f (e (φ k2)) - (c : ℝ) * f (e (φ k1)) :=
    sInt_twoPointSM_sub (he_ne (φ k2)) (he_ne (φ k1)) c c hc1 (hc2 (φ k2)) hc1 (hc2 (φ k1)) hf_lip hf0
  have hfk2 : f (e (φ k2)) = 1 := by change (if φ k2 = φ k2 then (1 : ℝ) else 0) = 1; simp
  have hfk1 : f (e (φ k1)) = 0 := by change (if φ k2 = φ k1 then (1 : ℝ) else 0) = 0; simp [hφ_ne.symm]
  rw [hfk2, hfk1] at hval
  have hc_val : (c : ℝ) = 1 / 2 := rfl
  linarith

private theorem main_disproof :
    ¬ ((∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X]
        (x₀ : X), KRCompact X x₀) ∨
      (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [MeasurableSpace E] [BorelSpace E],
        KRCompact (Metric.closedBall (0 : E) 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩) ∨
      (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [MeasurableSpace E] [BorelSpace E], KRCompact E 0)) := by
  rintro (h1 | h2 | h3)
  · exact not_KRCompact_real (h1 ℝ 0)
  · let _ : MeasurableSpace BSpace := borel BSpace
    have _ : BorelSpace BSpace := ⟨rfl⟩
    exact not_KRCompact_ball (h2 BSpace)
  · exact not_KRCompact_real (h3 ℝ)

end OMA.S_mo_456991

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456991.main) := OMA.S_mo_456991.main_disproof
