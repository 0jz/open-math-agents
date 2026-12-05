import OMAStatements.S_mo_135927
import Mathlib

namespace OMA.D135927

open MeasureTheory OMA.S_mo_135927

/-- Values of `cos (2 π t) + cos (2 π √2 t)` come arbitrarily close to `-2`. -/
lemma key_approx (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, Real.cos (2 * Real.pi * t) + Real.cos (2 * Real.pi * (Real.sqrt 2 * t))
      < -2 + ε := by
  have hd : Dense (AddSubgroup.closure {Real.sqrt 2, (1 : ℝ)} : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff]
    simpa using irrational_sqrt_two
  have hopen : IsOpen {z : ℝ | Real.cos (2 * Real.pi * (Real.sqrt 2 / 2 + z)) < -1 + ε} := by
    apply isOpen_lt
    · fun_prop
    · exact continuous_const
  have hne : ({z : ℝ | Real.cos (2 * Real.pi * (Real.sqrt 2 / 2 + z)) < -1 + ε}).Nonempty := by
    refine ⟨1 / 2 - Real.sqrt 2 / 2, ?_⟩
    have h0 : 2 * Real.pi * (Real.sqrt 2 / 2 + (1 / 2 - Real.sqrt 2 / 2)) = Real.pi := by ring
    show Real.cos (2 * Real.pi * (Real.sqrt 2 / 2 + (1 / 2 - Real.sqrt 2 / 2))) < -1 + ε
    rw [h0, Real.cos_pi]
    linarith
  obtain ⟨z, hz, hzU⟩ := hd.exists_mem_open hopen hne
  rw [SetLike.mem_coe, AddSubgroup.mem_closure_pair] at hz
  obtain ⟨k, m, hkm⟩ := hz
  refine ⟨1 / 2 + k, ?_⟩
  have h1 : Real.cos (2 * Real.pi * (1 / 2 + (k : ℝ))) = -1 := by
    have h0 : 2 * Real.pi * (1 / 2 + (k : ℝ)) = Real.pi + k * (2 * Real.pi) := by ring
    rw [h0, Real.cos_add_int_mul_two_pi, Real.cos_pi]
  have h2 : Real.cos (2 * Real.pi * (Real.sqrt 2 * (1 / 2 + (k : ℝ))))
      = Real.cos (2 * Real.pi * (Real.sqrt 2 / 2 + z)) := by
    have h0 : 2 * Real.pi * (Real.sqrt 2 / 2 + z)
        = 2 * Real.pi * (Real.sqrt 2 * (1 / 2 + (k : ℝ))) + m * (2 * Real.pi) := by
      rw [← hkm]
      simp only [zsmul_eq_mul, mul_one]
      ring
    rw [h0, Real.cos_add_int_mul_two_pi]
  rw [h1, h2]
  have h3 : Real.cos (2 * Real.pi * (Real.sqrt 2 / 2 + z)) < -1 + ε := hzU
  linarith

/-- `cos (2 π t) + cos (2 π √2 t)` has no global minimiser. -/
lemma no_min : ¬ ∃ s : ℝ, ∀ t : ℝ,
    Real.cos (2 * Real.pi * s) + Real.cos (2 * Real.pi * (Real.sqrt 2 * s))
      ≤ Real.cos (2 * Real.pi * t) + Real.cos (2 * Real.pi * (Real.sqrt 2 * t)) := by
  rintro ⟨s, hs⟩
  have hle : Real.cos (2 * Real.pi * s) + Real.cos (2 * Real.pi * (Real.sqrt 2 * s)) ≤ -2 := by
    by_contra hcon
    have hcon := not_le.mp hcon
    obtain ⟨t, ht⟩ := key_approx
      (Real.cos (2 * Real.pi * s) + Real.cos (2 * Real.pi * (Real.sqrt 2 * s)) + 2)
      (by linarith)
    have := hs t
    linarith
  have ha : Real.cos (2 * Real.pi * s) = -1 := by
    linarith [Real.neg_one_le_cos (2 * Real.pi * s),
      Real.neg_one_le_cos (2 * Real.pi * (Real.sqrt 2 * s))]
  have hb : Real.cos (2 * Real.pi * (Real.sqrt 2 * s)) = -1 := by
    linarith [Real.neg_one_le_cos (2 * Real.pi * s),
      Real.neg_one_le_cos (2 * Real.pi * (Real.sqrt 2 * s))]
  rw [Real.cos_eq_neg_one_iff] at ha hb
  obtain ⟨k, hk⟩ := ha
  obtain ⟨m, hm⟩ := hb
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs1 : 2 * s = 2 * k + 1 := by
    have h0 : Real.pi * (2 * s) = Real.pi * (2 * k + 1) := by linarith
    exact mul_left_cancel₀ hpi h0
  have hs2 : Real.sqrt 2 * (2 * s) = 2 * m + 1 := by
    have h0 : Real.pi * (Real.sqrt 2 * (2 * s)) = Real.pi * (2 * m + 1) := by linarith
    exact mul_left_cancel₀ hpi h0
  have hk0 : (2 * k + 1 : ℤ) ≠ 0 := by omega
  have hirr := (irrational_sqrt_two.mul_intCast hk0).ne_int (2 * m + 1)
  apply hirr
  push_cast
  rw [← hs1]
  exact hs2

lemma int_cos (ν : Measure (Space 1)) [IsFiniteMeasure ν] (ξ : Space 1) :
    Integrable (fun x : Space 1 => Real.cos (2 * Real.pi * inner ℝ ξ x)) ν := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (by fun_prop :
      Continuous fun x : Space 1 => Real.cos (2 * Real.pi * inner ℝ ξ x)).aestronglyMeasurable
  · simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _

lemma transform_eq (v ξ : Space 1) :
    transform ((4 : ENNReal)⁻¹ • (Measure.dirac v + Measure.dirac (-v)
        + Measure.dirac (Real.sqrt 2 • v) + Measure.dirac (-(Real.sqrt 2 • v)))) ξ
      = (Real.cos (2 * Real.pi * inner ℝ ξ v)
          + Real.cos (2 * Real.pi * (Real.sqrt 2 * inner ℝ ξ v))) / 2 := by
  unfold transform
  rw [integral_smul_measure, integral_add_measure (int_cos _ _) (int_cos _ _),
    integral_add_measure (int_cos _ _) (int_cos _ _),
    integral_add_measure (int_cos _ _) (int_cos _ _)]
  simp only [integral_dirac, inner_neg_right, real_inner_smul_right, mul_neg, Real.cos_neg,
    ENNReal.toReal_inv, smul_eq_mul]
  norm_num
  ring

lemma prob (v : Space 1) :
    IsProbabilityMeasure ((4 : ENNReal)⁻¹ • (Measure.dirac v + Measure.dirac (-v)
        + Measure.dirac (Real.sqrt 2 • v) + Measure.dirac (-(Real.sqrt 2 • v)))) := by
  constructor
  simp only [Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [show (1 : ENNReal) + 1 + 1 + 1 = 4 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma dirac_compl (a : Space 1) (ha : ‖a‖ ≤ 2) :
    Measure.dirac a (Metric.closedBall (0 : Space 1) 2)ᶜ = 0 := by
  rw [Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet.compl]
  simp [ha]

lemma supp (v : Space 1) (hv : ‖v‖ = 1) :
    ((4 : ENNReal)⁻¹ • (Measure.dirac v + Measure.dirac (-v)
        + Measure.dirac (Real.sqrt 2 • v) + Measure.dirac (-(Real.sqrt 2 • v))))
      (Metric.closedBall (0 : Space 1) 2)ᶜ = 0 := by
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hb : ‖Real.sqrt 2 • v‖ ≤ 2 := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact h2
  simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul]
  rw [dirac_compl v (by rw [hv]; norm_num), dirac_compl (-v) (by rw [norm_neg, hv]; norm_num),
    dirac_compl _ hb, dirac_compl _ (by rw [norm_neg]; exact hb)]
  simp

lemma refl (v : Space 1) :
    Measure.map (fun x : Space 1 => -x)
        ((4 : ENNReal)⁻¹ • (Measure.dirac v + Measure.dirac (-v)
          + Measure.dirac (Real.sqrt 2 • v) + Measure.dirac (-(Real.sqrt 2 • v))))
      = (4 : ENNReal)⁻¹ • (Measure.dirac v + Measure.dirac (-v)
          + Measure.dirac (Real.sqrt 2 • v) + Measure.dirac (-(Real.sqrt 2 • v))) := by
  have hm : Measurable (fun x : Space 1 => -x) := measurable_neg
  rw [Measure.map_smul, Measure.map_add _ _ hm, Measure.map_add _ _ hm, Measure.map_add _ _ hm,
    Measure.map_dirac' hm, Measure.map_dirac' hm, Measure.map_dirac' hm, Measure.map_dirac' hm]
  simp only [neg_neg]
  congr 1
  abel

end OMA.D135927

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135927.main) := by
  intro h
  have hv : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : OMA.S_mo_135927.Space 1)‖ = 1 := by
    simp
  generalize (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : OMA.S_mo_135927.Space 1) = v at hv
  have := OMA.D135927.prob v
  obtain ⟨ξ, hξ⟩ := h 1 (Metric.closedBall 0 2) (isCompact_closedBall 0 2)
    (convex_closedBall 0 2)
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by norm_num))⟩
    (fun x => by simp) _ (OMA.D135927.supp v hv) (OMA.D135927.refl v)
  apply OMA.D135927.no_min
  refine ⟨inner ℝ ξ v, fun t => ?_⟩
  have h1 := hξ (t • v)
  rw [OMA.D135927.transform_eq, OMA.D135927.transform_eq] at h1
  have ht : inner ℝ (t • v) v = t := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
    ring
  rw [ht] at h1
  linarith
