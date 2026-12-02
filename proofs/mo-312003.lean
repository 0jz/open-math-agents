import OMAStatements.S_mo_312003
import Mathlib

namespace OMA.W246c
open MeasureTheory OMA.S_mo_312003

abbrev Sp := EuclideanSpace ℝ (Fin 3 × Fin 2)

noncomputable def d (p : Fin 3 × Fin 2) : ℝ := if p.1 = 0 then 1 / 2 else 1

noncomputable def T : Sp →ₗ[ℝ] Sp := Matrix.toLpLin 2 2 (Matrix.diagonal d)

lemma T_apply (z : Sp) (p : Fin 3 × Fin 2) : T z p = d p * z p := by
  show Matrix.mulVec (Matrix.diagonal d) _ p = _
  rw [Matrix.mulVec_diagonal]; rfl

lemma detT : LinearMap.det T = 1 / 4 := by
  show LinearMap.det (Matrix.toLin (PiLp.basisFun 2 ℝ _) (PiLp.basisFun 2 ℝ _)
    (Matrix.diagonal d)) = _
  rw [LinearMap.det_toLin, Matrix.det_diagonal]
  simp [Fintype.prod_prod_type, Fin.prod_univ_three, d]
  norm_num

def Q (z : Sp) : Prop :=
  |z (1, 0) - 1| ≤ 1 / 10 ∧ |z (1, 1)| ≤ 1 / 10 ∧ |z (2, 0) - 1| ≤ 1 / 10 ∧ |z (2, 1)| ≤ 1 / 10

def m (z : Sp) : ℝ := z (0, 0) ^ 2 + z (0, 1) ^ 2

def S (r : ℝ) : Set Sp := {z | m z ≤ r ∧ Q z}

noncomputable def h (z : Sp) : ENNReal := ENNReal.ofReal (1 / m z)

noncomputable def G (r : ℝ) (z : Sp) : ENNReal := (S r).indicator h z

lemma cpt (p : Fin 3 × Fin 2) : Continuous (fun z : Sp => z p) :=
  (EuclideanSpace.proj p).continuous

lemma cm : Continuous m := ((cpt (0, 0)).pow 2).add ((cpt (0, 1)).pow 2)

lemma closedS (r : ℝ) : IsClosed (S r) := by
  show IsClosed ({z : Sp | m z ≤ r} ∩ ({z : Sp | |z (1, 0) - 1| ≤ 1 / 10} ∩
    ({z : Sp | |z (1, 1)| ≤ 1 / 10} ∩ ({z : Sp | |z (2, 0) - 1| ≤ 1 / 10} ∩
      {z : Sp | |z (2, 1)| ≤ 1 / 10}))))
  exact (isClosed_le cm continuous_const).inter
    ((isClosed_le ((cpt (1, 0)).sub continuous_const).abs continuous_const).inter
    ((isClosed_le (cpt (1, 1)).abs continuous_const).inter
    ((isClosed_le ((cpt (2, 0)).sub continuous_const).abs continuous_const).inter
    (isClosed_le (cpt (2, 1)).abs continuous_const))))

lemma mh : Measurable h := ENNReal.measurable_ofReal.comp (measurable_const.div cm.measurable)

lemma mG (r : ℝ) : Measurable (G r) := mh.indicator (closedS r).measurableSet

lemma mT (z : Sp) : m (T z) = m z / 4 := by
  simp only [m, T_apply, d]; norm_num; ring

lemma QT (z : Sp) : Q (T z) ↔ Q z := by
  simp [Q, T_apply, d]

lemma GT (z : Sp) : G (1 / 400) (T z) = 4 * G (1 / 100) z := by
  have hS : T z ∈ S (1 / 400) ↔ z ∈ S (1 / 100) := by
    show (m (T z) ≤ 1 / 400 ∧ Q (T z)) ↔ (m z ≤ 1 / 100 ∧ Q z)
    rw [mT, QT]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  by_cases hz : z ∈ S (1 / 100)
  · have hz' := hS.2 hz
    simp only [G, Set.indicator_of_mem hz, Set.indicator_of_mem hz', h, mT]
    rw [show (1 : ℝ) / (m z / 4) = 4 * (1 / m z) by ring,
      ENNReal.ofReal_mul (by norm_num)]
    simp
  · have hz' : T z ∉ S (1 / 400) := fun hh => hz (hS.1 hh)
    show (S _).indicator h (T z) = 4 * (S _).indicator h z
    rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz', mul_zero]

lemma Jeq : ∫⁻ z, G (1 / 400) z = ∫⁻ z, G (1 / 100) z := by
  have hmap : Measure.map T (volume : Measure Sp) = (4 : ENNReal) • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [detT]; norm_num), detT]
    norm_num
  have h1 : ∫⁻ z, G (1 / 400) z ∂(Measure.map T (volume : Measure Sp)) =
      ∫⁻ z, G (1 / 400) (T z) :=
    lintegral_map (mG _) T.continuous_of_finiteDimensional.measurable
  rw [hmap, lintegral_smul_measure] at h1
  simp only [GT] at h1
  rw [lintegral_const_mul 4 (mG _), smul_eq_mul] at h1
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).1 h1

def O : Set Sp := {z | 1 / 400 < m z ∧ m z < 1 / 100 ∧ |z (1, 0) - 1| < 1 / 10 ∧
  |z (1, 1)| < 1 / 10 ∧ |z (2, 0) - 1| < 1 / 10 ∧ |z (2, 1)| < 1 / 10}

lemma openO : IsOpen O := by
  show IsOpen ({z : Sp | 1 / 400 < m z} ∩ ({z : Sp | m z < 1 / 100} ∩
    ({z : Sp | |z (1, 0) - 1| < 1 / 10} ∩
    ({z : Sp | |z (1, 1)| < 1 / 10} ∩ ({z : Sp | |z (2, 0) - 1| < 1 / 10} ∩
      {z : Sp | |z (2, 1)| < 1 / 10})))))
  exact (isOpen_lt continuous_const cm).inter ((isOpen_lt cm continuous_const).inter
    ((isOpen_lt ((cpt (1, 0)).sub continuous_const).abs continuous_const).inter
    ((isOpen_lt (cpt (1, 1)).abs continuous_const).inter
    ((isOpen_lt ((cpt (2, 0)).sub continuous_const).abs continuous_const).inter
    (isOpen_lt (cpt (2, 1)).abs continuous_const)))))

lemma neO : O.Nonempty := by
  refine ⟨WithLp.toLp 2 (fun p : Fin 3 × Fin 2 =>
    if p = (0, 0) then (3 / 40 : ℝ) else if p.2 = 0 then 1 else 0), ?_⟩
  show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  simp +decide [m]
  norm_num

lemma Jtop : ∫⁻ z, G (1 / 100) z = ⊤ := by
  by_contra hJ
  have hsplit : ∀ z, G (1 / 100) z = G (1 / 400) z +
      ({z : Sp | 1 / 400 < m z ∧ z ∈ S (1 / 100)}).indicator h z := by
    intro z
    by_cases h1 : z ∈ S (1 / 100)
    · by_cases h2 : m z ≤ 1 / 400
      · have h3 : z ∈ S (1 / 400) := ⟨h2, h1.2⟩
        have h4 : z ∉ {z : Sp | 1 / 400 < m z ∧ z ∈ S (1 / 100)} := fun hh => absurd h2 (not_le.2 hh.1)
        show (S _).indicator h z = (S _).indicator h z + _
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h3, Set.indicator_of_notMem h4, add_zero]
      · have h3 : z ∉ S (1 / 400) := fun hh => h2 hh.1
        have h4 : z ∈ {z : Sp | 1 / 400 < m z ∧ z ∈ S (1 / 100)} := ⟨not_le.1 h2, h1⟩
        show (S _).indicator h z = (S _).indicator h z + _
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h3, Set.indicator_of_mem h4, zero_add]
    · have h3 : z ∉ S (1 / 400) := fun hh => h1 ⟨by linarith [hh.1], hh.2⟩
      have h4 : z ∉ {z : Sp | 1 / 400 < m z ∧ z ∈ S (1 / 100)} := fun hh => h1 hh.2
      show (S _).indicator h z = (S _).indicator h z + _
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h3, Set.indicator_of_notMem h4, add_zero]
  have hms : MeasurableSet {z : Sp | 1 / 400 < m z ∧ z ∈ S (1 / 100)} :=
    (isOpen_lt continuous_const cm).measurableSet.inter (closedS _).measurableSet
  have hmK : Measurable (({z : Sp | 1 / 400 < m z ∧ z ∈ S (1 / 100)}).indicator h) :=
    mh.indicator hms
  have e1 : ∫⁻ z, G (1 / 100) z = (∫⁻ z, G (1 / 400) z) +
      ∫⁻ z, ({z : Sp | 1 / 400 < m z ∧ z ∈ S (1 / 100)}).indicator h z := by
    rw [lintegral_congr hsplit]
    exact lintegral_add_left (μ := (volume : Measure Sp)) (mG (1 / 400)) (({z : Sp | 1 / 400 < m z ∧ z ∈ S (1 / 100)}).indicator h)
  rw [Jeq] at e1
  have e2 : ∫⁻ z, ({z : Sp | 1 / 400 < m z ∧ z ∈ S (1 / 100)}).indicator h z = 0 := by
    have e3 : (∫⁻ z, G (1 / 100) z) + 0 = (∫⁻ z, G (1 / 100) z) +
      ∫⁻ z, ({z : Sp | 1 / 400 < m z ∧ z ∈ S (1 / 100)}).indicator h z := by
      rw [add_zero]; exact e1
    exact ((ENNReal.add_right_inj hJ).1 e3).symm
  rw [lintegral_eq_zero_iff hmK] at e2
  have hpos : 0 < volume O := openO.measure_pos volume neO
  have hnull : volume O = 0 := by
    apply measure_mono_null _ (ae_iff.1 e2)
    intro z hz
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hz
    have h4 : z ∈ {z : Sp | 1 / 400 < m z ∧ z ∈ S (1 / 100)} :=
      ⟨a1, a2.le, a3.le, a4.le, a5.le, a6.le⟩
    show ¬ (({z : Sp | 1 / 400 < m z ∧ z ∈ S (1 / 100)}).indicator h z = 0)
    rw [Set.indicator_of_mem h4]
    simp only [h, ENNReal.ofReal_eq_zero, not_le]
    have : 0 < m z := by linarith
    positivity
  exact hpos.ne' hnull

def E3 : Finset (Sym2 (Fin 3)) := {s(0, 1), s(0, 2)}

lemma sq_small {x : ℝ} (hx : x ^ 2 ≤ 1 / 100) : |x| ≤ 1 / 10 := by
  rw [abs_le]; constructor <;> nlinarith

lemma inAnn {z : Sp} (hz : z ∈ S (1 / 100)) : z ∈ annulus 3 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hz
  rw [abs_le] at h1 h2 h3 h4
  have hn : ‖z‖ = Real.sqrt (z (0, 0) ^ 2 + z (0, 1) ^ 2 + (z (1, 0) ^ 2 + z (1, 1) ^ 2) +
      (z (2, 0) ^ 2 + z (2, 1) ^ 2)) := by
    rw [EuclideanSpace.norm_eq]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
  have h0' : z (0, 0) ^ 2 + z (0, 1) ^ 2 ≤ 1 / 100 := h0
  constructor
  · rw [hn, Real.lt_sqrt (by norm_num)]
    nlinarith [sq_nonneg (z (0, 0)), sq_nonneg (z (0, 1)), sq_nonneg (z (1, 1)), sq_nonneg (z (2, 1))]
  · rw [hn, Real.sqrt_lt' (by norm_num)]
    nlinarith [sq_nonneg (z (0, 0)), sq_nonneg (z (0, 1)), sq_nonneg (z (1, 1)), sq_nonneg (z (2, 1))]

lemma lower {z : Sp} (hz : z ∈ S (1 / 100)) (hm : 0 < m z) :
    1 / 4 * (1 / m z) ≤ ‖integrand E3 ∅ z‖ := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hz
  have h0' : z (0, 0) ^ 2 + z (0, 1) ^ 2 ≤ 1 / 100 := h0
  have b0 : |z (0, 0)| ≤ 1 / 10 := sq_small (by nlinarith [sq_nonneg (z (0, 1))])
  rw [abs_le] at h1 h2 h3 h4 b0
  set a := coord z 0 with ha
  set b := coord z 1 with hb
  set c := coord z 2 with hc
  have are : a.re = z (0, 0) := by simp [ha, coord]
  have aim : a.im = z (0, 1) := by simp [ha, coord]
  have bre : b.re = z (1, 0) := by simp [hb, coord]
  have bim : b.im = z (1, 1) := by simp [hb, coord]
  have cre : c.re = z (2, 0) := by simp [hc, coord]
  have cim : c.im = z (2, 1) := by simp [hc, coord]
  have na : ‖a‖ ^ 2 = m z := by
    rw [Complex.sq_norm, Complex.normSq_apply, are, aim]; simp only [m]; ring
  have a0 : a ≠ 0 := by
    intro h; rw [h] at na; simp at na; linarith
  have b0' : b ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [bre] at this; simp at this; linarith
  have c0 : c ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [cre] at this; simp at this; linarith
  have hall : ∀ i : Fin 3, coord z i ≠ 0 := by
    intro i; fin_cases i
    · exact a0
    · exact b0'
    · exact c0
  have hval : integrand E3 ∅ z = (b - a) ^ 2 * (c - a) ^ 2 / (a ^ 2 * (b * c)) := by
    have hne : (s(0, 1) : Sym2 (Fin 3)) ≠ s(0, 2) := by decide
    simp only [integrand, if_pos hall, E3, Finset.prod_pair hne, Finset.prod_empty, mul_one]
    show (a / b + b / a - 2) * (a / c + c / a - 2) = _
    field_simp
    ring
  have nba : 8 / 10 ≤ ‖b - a‖ := by
    refine le_trans ?_ (Complex.re_le_norm (b - a))
    rw [Complex.sub_re, bre, are]; linarith
  have nca : 8 / 10 ≤ ‖c - a‖ := by
    refine le_trans ?_ (Complex.re_le_norm (c - a))
    rw [Complex.sub_re, cre, are]; linarith
  have nb : ‖b‖ ≤ 12 / 10 := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im b) ?_
    rw [bre, bim]
    have := abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2] ⟩ |>.trans (le_refl (11 / 10 : ℝ)) (a := |z (1, 0)|)
    have := abs_le.2 h2
    linarith
  have nc : ‖c‖ ≤ 12 / 10 := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im c) ?_
    rw [cre, cim]
    have := abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2] ⟩ |>.trans (le_refl (11 / 10 : ℝ)) (a := |z (2, 0)|)
    have := abs_le.2 h4
    linarith
  have pb : 0 < ‖b‖ := norm_pos_iff.2 b0'
  have pc : 0 < ‖c‖ := norm_pos_iff.2 c0
  rw [hval, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, na]
  rw [show (1 : ℝ) / 4 * (1 / m z) = 1 / (4 * m z) by field_simp,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have s1 : (8 / 10 : ℝ) ^ 2 ≤ ‖b - a‖ ^ 2 := pow_le_pow_left₀ (by norm_num) nba 2
  have s2 : (8 / 10 : ℝ) ^ 2 ≤ ‖c - a‖ ^ 2 := pow_le_pow_left₀ (by norm_num) nca 2
  have s3 : (8 / 10 : ℝ) ^ 2 * (8 / 10 : ℝ) ^ 2 ≤ ‖b - a‖ ^ 2 * ‖c - a‖ ^ 2 :=
    mul_le_mul s1 s2 (by norm_num) (by positivity)
  have s4 : ‖b‖ * ‖c‖ ≤ 12 / 10 * (12 / 10) := mul_le_mul nb nc pc.le (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left s4 hm.le, mul_le_mul_of_nonneg_left s3 hm.le]

lemma notInt : ¬ Integrable (integrand E3 ∅) (volume.restrict (annulus 3)) := by
  intro hint
  have hfin : ∫⁻ z in annulus 3, ‖integrand E3 ∅ z‖ₑ < ⊤ := hint.2
  have hle : ∫⁻ z, ENNReal.ofReal (1 / 4) * G (1 / 100) z ≤
      ∫⁻ z in annulus 3, ‖integrand E3 ∅ z‖ₑ := by
    have hann : MeasurableSet (annulus 3) :=
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).measurableSet
    rw [← lintegral_indicator hann]
    apply lintegral_mono
    intro z
    by_cases hz : z ∈ S (1 / 100)
    · simp only [G, Set.indicator_of_mem hz, Set.indicator_of_mem (inAnn hz), h]
      by_cases hm : 0 < m z
      · rw [← ENNReal.ofReal_mul (by norm_num), ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (lower hz hm)
      · have : m z = 0 := le_antisymm (not_lt.1 hm) (by simp only [m]; positivity)
        simp [this]
    · show _ * (S _).indicator h z ≤ _
      rw [Set.indicator_of_notMem hz, mul_zero]
      exact bot_le
  rw [lintegral_const_mul _ (mG _), Jtop, ENNReal.mul_top (by norm_num)] at hle
  exact (lt_of_le_of_lt hle hfin).ne rfl

end OMA.W246c

open MeasureTheory OMA.S_mo_312003 OMA.W246c in
theorem OMA.solution : type_of% @OMA.S_mo_312003.main := by
  refine ⟨3, by norm_num, E3, ∅, ?_, by simp, ?_, integral_undef notInt⟩
  · intro e he
    simp only [E3, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp
  · intro e he
    simp at he
