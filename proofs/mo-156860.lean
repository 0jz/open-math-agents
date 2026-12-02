import OMAStatements.S_mo_156860

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology ENNReal

namespace OMA

abbrev MomentSpace := ℕ → ℝ

noncomputable def momentCurve (t : unitInterval) : MomentSpace := fun j => (t : ℝ) ^ j

lemma momentCurve_cont : Continuous momentCurve := by
  exact continuous_pi fun j => continuous_subtype_val.pow j

noncomputable def momentHull : Set MomentSpace := convexHull ℝ (range momentCurve)

noncomputable def momentLaw : Measure MomentSpace := Measure.map momentCurve volume

lemma momentHull_repr (x : MomentSpace) (hx : x ∈ momentHull) :
    ∃ (n : ℕ) (w : stdSimplex ℝ (Fin n)) (z : Fin n → unitInterval),
      (∑ i, (w : Fin n → ℝ) i • momentCurve (z i)) = x := by
  classical
  obtain ⟨ι, hι, w, z, hnonneg, hsum, hz, hxsum⟩ :=
    mem_convexHull_iff_exists_fintype.mp hx
  choose t ht using hz
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, ⟨w ∘ e.symm, fun j => hnonneg _, ?_⟩, t ∘ e.symm, ?_⟩
  · exact (e.symm.sum_comp w).trans hsum
  · change (∑ i, w (e.symm i) • momentCurve (t (e.symm i))) = x
    simpa only [ht] using (e.symm.sum_comp fun i => w i • z i).trans hxsum

lemma momentHull_meas : MeasurableSet momentHull := by
  classical
  let F (n : ℕ) (p : stdSimplex ℝ (Fin n) × (Fin n → unitInterval)) : MomentSpace :=
    ∑ i, (p.1 : Fin n → ℝ) i • momentCurve (p.2 i)
  have hF (n : ℕ) : Continuous (F n) := by
    apply continuous_finsetSum
    intro i hi
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
      (momentCurve_cont.comp ((continuous_apply i).comp continuous_snd))
  have heq : momentHull = ⋃ n, range (F n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, w, z, h⟩ := momentHull_repr x hx
      exact mem_iUnion.mpr ⟨n, ⟨(w,z), h⟩⟩
    · intro hx
      obtain ⟨n, ⟨w, z⟩, rfl⟩ := mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype w.val (momentCurve ∘ z) w.property.1
        w.property.2 (fun i => mem_range_self (z i)) rfl
  rw [heq]
  exact MeasurableSet.iUnion fun n => (isCompact_range (hF n)).isClosed.measurableSet

noncomputable def polyTest (p : Polynomial ℝ) : MomentSpace →L[ℝ] ℝ :=
  p.sum fun j a => a • ContinuousLinearMap.proj j

lemma polyTest_eval (p : Polynomial ℝ) (t : unitInterval) :
    polyTest p (momentCurve t) = p.eval (t : ℝ) := by
  simp [polyTest, Polynomial.eval_eq_sum, Polynomial.sum, momentCurve, smul_eq_mul]

lemma momentDecay (q : unitInterval → ℝ) (hq : Continuous q)
    (hn : ∀ t, 0 ≤ q t) (hp : ∀ᵐ t ∂(volume : Measure unitInterval), 0 < q t) :
    Tendsto (fun n : ℕ => ∫⁻ t : unitInterval, ENNReal.ofReal (Real.exp (-(n : ℝ) * q t)))
      atTop (𝓝 0) := by
  have hm (n : ℕ) : Measurable (fun t => ENNReal.ofReal (Real.exp (-(n : ℝ) * q t))) :=
    (Real.continuous_exp.comp (continuous_const.mul hq)).measurable.ennreal_ofReal
  have hb (n : ℕ) : ∀ᵐ t ∂(volume : Measure unitInterval),
      ENNReal.ofReal (Real.exp (-(n : ℝ) * q t)) ≤ 1 := by
    filter_upwards [] with t
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (hn t)))
  have ht : ∀ᵐ t ∂(volume : Measure unitInterval),
      Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(n : ℝ) * q t))) atTop (𝓝 0) := by
    filter_upwards [hp] with t ht
    have he : Tendsto (fun n : ℕ => -(n : ℝ) * q t) atTop atBot := by
      have hq0 := tendsto_natCast_atTop_atTop (R := ℝ)
      have hn0 := tendsto_neg_atTop_atBot.comp hq0
      simpa only [Function.comp_apply, neg_mul, mul_comm] using
        (tendsto_const_mul_atBot_of_pos ht).mpr hn0
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp he))
  simpa using tendsto_lintegral_of_dominated_convergence (fun _ : unitInterval => 1)
    hm hb (by simp) ht

lemma momentHull_rate (x : MomentSpace) (hx : x ∈ momentHull) :
    S_mo_156860.rateFunction momentLaw x = ⊤ := by
  classical
  obtain ⟨m, w, z, hsum⟩ := momentHull_repr x hx
  let p : Polynomial ℝ := ∏ i : Fin m, (Polynomial.X - Polynomial.C (z i : ℝ)) ^ 2
  have hp (t : unitInterval) : p.eval (t : ℝ) = ∏ i : Fin m, ((t : ℝ) - (z i : ℝ)) ^ 2 := by
    simp [p, Polynomial.eval_prod]
  have hzero (i : Fin m) : polyTest p (momentCurve (z i)) = 0 := by
    rw [polyTest_eval, hp]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hx0 : polyTest p x = 0 := by
    rw [← hsum, map_sum]
    simp [hzero]
  have hnonneg (t : unitInterval) : 0 ≤ p.eval (t : ℝ) := by
    rw [hp]
    exact Finset.prod_nonneg fun i _ => sq_nonneg _
  have hpos : ∀ᵐ (t : unitInterval) ∂(volume : Measure unitInterval), 0 < p.eval (t : ℝ) := by
    have hne (i : Fin m) : ∀ᵐ t ∂(volume : Measure unitInterval), t ≠ z i := by
      simp [ae_iff]
    filter_upwards [ae_all_iff.mpr hne] with t ht
    rw [hp]
    exact Finset.prod_pos fun i _ => sq_pos_of_ne_zero (sub_ne_zero.mpr
      (fun h => ht i (Subtype.ext h)))
  let f (n : ℕ) : MomentSpace →L[ℝ] ℝ := (-(n : ℝ)) • polyTest p
  let M (n : ℕ) : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (Real.exp (f n y)) ∂momentLaw
  have hM : Tendsto M atTop (𝓝 0) := by
    have hEq : M = fun n : ℕ => ∫⁻ t : unitInterval,
        ENNReal.ofReal (Real.exp (-(n : ℝ) * p.eval (t : ℝ))) := by
      funext n
      calc
        M n = ∫⁻ t : unitInterval, ENNReal.ofReal (Real.exp (f n (momentCurve t))) :=
          lintegral_map ((Real.continuous_exp.comp (f n).continuous).measurable.ennreal_ofReal)
            momentCurve_cont.measurable
        _ = _ := by simp [f, polyTest_eval, smul_eq_mul]
    rw [hEq]
    exact momentDecay (fun t => p.eval (t : ℝ))
      (p.continuous.comp continuous_subtype_val) hnonneg hpos
  have hlim : Tendsto (fun n => -ENNReal.log (M n)) atTop (𝓝 (⊤ : EReal)) := by
    simpa only [Function.comp_def, ENNReal.logOrderIso_apply, ENNReal.log_zero, EReal.neg_bot] using
      (continuous_neg.continuousAt.tendsto.comp
        (ENNReal.logOrderIso.continuous.continuousAt.tendsto.comp hM))
  refine top_unique (le_of_tendsto hlim (Eventually.of_forall fun n => ?_))
  have hf0 : f n x = 0 := by simp [f, hx0]
  unfold S_mo_156860.rateFunction
  simpa [hf0, M] using
    (le_iSup (fun g : MomentSpace →L[ℝ] ℝ =>
      (g x : EReal) - ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp (g y)) ∂momentLaw)) (f n))

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_156860.main := by
  classical
  have hmE : borel MomentSpace = (inferInstance : MeasurableSpace MomentSpace) :=
    (BorelSpace.measurable_eq (α := MomentSpace)).symm
  refine ⟨MomentSpace, inferInstance, inferInstance, ?_⟩
  rw [hmE]
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, momentLaw, momentHull, ?_,
    convex_convexHull ℝ _, momentHull_meas, 1, by decide, unitInterval, inferInstance,
    volume, fun _ => momentCurve, inferInstance, ?_, ?_, ?_⟩
  · constructor
    rw [momentLaw, Measure.map_apply momentCurve_cont.measurable MeasurableSet.univ]
    simp
  · intro k
    exact ⟨momentCurve_cont.measurable, ⟨momentCurve_cont.measurable.aemeasurable, rfl⟩⟩
  · exact iIndepFun.of_subsingleton
  · have hI : sInf (S_mo_156860.rateFunction momentLaw '' momentHull) = ⊤ := by
      refine top_unique (le_sInf ?_)
      rintro _ ⟨x, hx, rfl⟩
      rw [momentHull_rate x hx]
    have hev : {ω : unitInterval | (1 / ((1 : ℕ) : ℝ)) •
        (∑ k : Fin 1, (fun _ => momentCurve) k ω) ∈ momentHull} = univ := by
      apply eq_univ_of_forall
      intro ω
      simpa [momentHull] using (subset_convexHull ℝ (range momentCurve) (mem_range_self ω))
    rw [hI, hev]
    simp
