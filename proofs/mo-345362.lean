import OMAStatements.S_mo_345362

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_345362.main := by
  intro d hd
  dsimp only
  let E := Fin d → ℝ
  let : MeasurableSpace C(E, E) := borel C(E, E)
  have : BorelSpace C(E, E) := ⟨rfl⟩
  let φ : ℝ → C(E, E) := fun t => ContinuousMap.const E (fun _ : Fin d => t)
  have hφ_cont : Continuous φ :=
    ContinuousMap.continuous_of_continuous_uncurry φ (continuous_pi fun _ => continuous_fst)
  have hφ_meas : Measurable φ := hφ_cont.measurable
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ h
    have h0 := congrArg (fun f : C(E, E) => f (0 : E) ⟨0, hd⟩) h
    exact h0
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  refine ⟨ν.map φ, ?_, ?_, ?_⟩
  · exact Measure.isProbabilityMeasure_map hφ_meas.aemeasurable
  · refine ⟨fun f => ?_⟩
    rw [Measure.map_apply hφ_meas (measurableSet_singleton f)]
    rcases (φ ⁻¹' {f}).eq_empty_or_nonempty with hempty | ⟨t, ht⟩
    · simp [hempty]
    · have hsub : φ ⁻¹' {f} ⊆ {t} := by
        intro s hs
        exact hφ_inj (hs.trans ht.symm)
      refine measure_mono_null hsub ?_
      rw [Measure.restrict_apply (measurableSet_singleton t)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton t)
  · intro g
    have hcomp_cont : Continuous (fun f : C(E, E) => f.comp g) :=
      ContinuousMap.continuous_of_continuous_uncurry _
        (continuous_eval.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd)))
    rw [Measure.map_map hcomp_cont.measurable hφ_meas]
    have hcomp_eq : (fun f : C(E, E) => f.comp g) ∘ φ = φ := by
      funext t
      ext x i
      rfl
    rw [hcomp_eq]
