import OMAStatements.S_mo_195892

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.S_mo_195892

universe u

lemma oma_not_unrestricted {α : Type u} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {A : Set α} (hA : MeasurableSet A) (hhalf : μ A = ENNReal.ofReal (1 / 2)) :
    ¬ bousquetDeviation.{u} False := by
  classical
  intro H
  let spike (a : α) : α → ℝ := ({a} : Set α).indicator (fun _ => 16)
  let F : Set (α → ℝ) := spike '' A
  have hne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hhalf
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2))) hhalf.symm
  have hF : F.Nonempty := hne.image _
  have hgood : ∀ f ∈ F, Measurable f ∧ MemLp f 2 μ ∧
      (∫ x, f x ∂μ) = 0 ∧ (∀ᵐ x ∂μ, f x ≤ 1) ∧ variance f μ ≤ 1 := by
    rintro f ⟨a, _, rfl⟩
    have hnull : ∀ᵐ x ∂μ, x ≠ a := by
      rw [ae_iff]
      simp
    have ha : spike a =ᵐ[μ] (0 : α → ℝ) := by
      filter_upwards [hnull] with x hx
      exact Set.indicator_of_notMem (s := ({a} : Set α)) hx (fun _ => (16 : ℝ))
    refine ⟨measurable_const.indicator (measurableSet_singleton a),
      (memLp_const (16 : ℝ)).indicator (measurableSet_singleton a), ?_, ?_, ?_⟩
    · simpa using integral_congr_ae ha
    · filter_upwards [ha] with x hx
      rw [hx]
      norm_num
    · rw [variance_congr ha, variance_zero]
      norm_num
  let P : Measure (Fin 1 → α) := Measure.pi (fun _ : Fin 1 => μ)
  let S (x : Fin 1 → α) : Set ℝ := Set.range (fun f : F => ∑ i : Fin 1, f.1 (x i))
  let Z (x : Fin 1 → α) : ℝ := sSup (S x)
  let B : Set (Fin 1 → α) := Function.eval 0 ⁻¹' A
  have heval : MeasurePreserving (Function.eval (0 : Fin 1)) P μ :=
    measurePreserving_eval (fun _ : Fin 1 => μ) 0
  have hB : MeasurableSet B := heval.measurable hA
  have hPB : P B = ENNReal.ofReal (1 / 2) := (heval.measure_preimage hA.nullMeasurableSet).trans hhalf
  have hZ : Z = B.indicator (fun _ => 16) := by
    funext x
    have hub : ∀ y ∈ S x, y ≤ B.indicator (fun _ => 16) x := by
      rintro _ ⟨⟨f, hf⟩, rfl⟩
      rcases hf with ⟨a, ha, rfl⟩
      simp only [Fin.sum_univ_one]
      change spike a (x 0) ≤ _
      by_cases hx : x 0 = a
      · have hb : x ∈ B := by change x 0 ∈ A; simpa [hx] using ha
        simp [spike, hx, hb]
      · simp only [spike, Set.indicator_of_notMem (show x 0 ∉ ({a} : Set α) from hx)]
        by_cases hb : x ∈ B <;> simp [hb]
    have hmem : B.indicator (fun _ => 16) x ∈ S x := by
      by_cases hx : x ∈ B
      · refine ⟨⟨spike (x 0), ⟨x 0, hx, rfl⟩⟩, ?_⟩
        simp [spike, hx]
      · obtain ⟨a, ha⟩ := hne
        have hxa : x 0 ≠ a := fun e => hx (show x 0 ∈ A from e ▸ ha)
        refine ⟨⟨spike a, ⟨a, ha, rfl⟩⟩, ?_⟩
        simp [spike, hx, hxa]
    exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)
  have hm : (∫ x, Z x ∂P) = 8 := by
    rw [hZ, integral_indicator_const 16 hB]
    change (P B).toReal • (16 : ℝ) = 8
    rw [hPB, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have ht := (H α μ 1 (by norm_num) F hF False.elim 1 (by norm_num) hgood).2.2 1 (by norm_num) |>.2
  change P {x | (∫ y, Z y ∂P) + Real.sqrt (2 * ((1 : ℕ) * (1 : ℝ) +
    2 * (∫ y, Z y ∂P)) * 1) + 1 / 3 ≤ Z x} ≤ ENNReal.ofReal (Real.exp (-1)) at ht
  rw [hm] at ht
  have hsub : B ⊆ {x | (8 : ℝ) + Real.sqrt (2 * ((1 : ℕ) * (1 : ℝ) + 2 * 8) * 1) + 1 / 3 ≤ Z x} := by
    intro x hx
    rw [Set.mem_ofPred_eq, hZ, Set.indicator_of_mem hx]
    have hs : Real.sqrt 34 ≤ 6 := (Real.sqrt_le_iff).2 (by norm_num)
    norm_num at *
    linarith
  have hle := (measure_mono hsub).trans ht
  rw [hPB] at hle
  have hexp : Real.exp (-1) < (1 : ℝ) / 2 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    rw [Real.exp_neg, ← div_eq_inv_mul]
    have hh : 1 + (1 : ℝ) < Real.exp 1 := Real.add_one_lt_exp (by norm_num)
    exact (div_lt_iff₀ (Real.exp_pos 1)).2 (by linarith)
  exact (not_lt_of_ge hle) ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hexp)

lemma oma_all_universes : unrestrictedBousquetExtensionFails.{u} := by
  classical
  intro _
  let ν : Measure ℝ := volume.restrict (Set.Icc 0 1)
  let μ : Measure (ULift.{u} ℝ) := ν.map ULift.up
  have : IsProbabilityMeasure μ := ⟨by
    rw [Measure.map_apply measurable_up MeasurableSet.univ]
    simp [ν, Real.volume_Icc]⟩
  have : MeasurableSingletonClass (ULift.{u} ℝ) := ⟨fun a => by
    have he : ULift.down ⁻¹' ({a.down} : Set ℝ) = {a} := by
      ext b
      change b.down = a.down ↔ b = a
      exact ⟨ULift.ext b a, congrArg ULift.down⟩
    rw [← he]
    exact measurable_down (measurableSet_singleton _)⟩
  have : NullSingletonClass μ := ⟨fun a => by
    rw [Measure.map_apply measurable_up (measurableSet_singleton a)]
    have hpre : ULift.up ⁻¹' ({a} : Set (ULift.{u} ℝ)) = {a.down} := by
      ext x
      change ULift.up x = a ↔ x = a.down
      exact ⟨congrArg ULift.down, ULift.ext _ _⟩
    rw [hpre]
    change volume.restrict (Set.Icc (0 : ℝ) 1) {a.down} = 0
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton _)⟩
  apply oma_not_unrestricted μ (A := ULift.down ⁻¹' Set.Icc (0 : ℝ) (1 / 2))
  · exact measurable_down measurableSet_Icc
  · rw [Measure.map_apply measurable_up (measurable_down measurableSet_Icc)]
    change ν (Set.Icc 0 (1 / 2)) = _
    rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num)), Real.volume_Icc]
    norm_num

end OMA.S_mo_195892

theorem OMA.solution : type_of% @OMA.S_mo_195892.main := by
  exact OMA.S_mo_195892.oma_all_universes
