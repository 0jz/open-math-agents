import OMAStatements.S_mo_311851
import Mathlib

open scoped ZeroAtInfty in
open MeasureTheory in
theorem OMA.W258.aux.{u, v} (X : Type u) (𝕜 : Type v) [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [RCLike 𝕜]
    (A : Submodule 𝕜 C₀(X, 𝕜)) (_hA : IsClosed (A : Set C₀(X, 𝕜))) :
    ∃ J : A →ₗ[𝕜] C(WeakDual 𝕜 A, 𝕜),
      Function.Injective J ∧ (∀ a ℓ, J a ℓ = ℓ a) ∧
      ∃ S : Set (WeakDual 𝕜 A), IsClosed S ∧
        ∃ δ : C(X, S), (∀ x a, (δ x).val a = (a.val : C₀(X, 𝕜)) x) ∧
        let : MeasurableSpace S := borel S
        ∀ (F : StrongDual 𝕜 A) (μ : VectorMeasure X 𝕜),
          IsFiniteMeasure μ.variation → μ.variation.Regular →
          (μ.variation Set.univ).toReal =
            sSup ((fun a : A => ‖F a‖) '' {a : A | ‖a‖ ≤ 1}) →
          (∀ a : A, F a = μ.integral (fun x => a.val x) (ContinuousLinearMap.mul ℝ 𝕜)) →
          ∃ ν : VectorMeasure S 𝕜, ν.variation.Regular ∧
            (∀ E : Set S, MeasurableSet E → ν E = μ (δ ⁻¹' E)) ∧
            (∀ a : A, F a = ν.integral (fun s => J a s.val) (ContinuousLinearMap.mul ℝ 𝕜)) := by
  classical
  have hnorm : ∀ (a : A) (x : X), ‖(a : C₀(X, 𝕜)) x‖ ≤ 1 * ‖a‖ := by
    intro a x
    rw [one_mul]
    have h1 := (a : C₀(X, 𝕜)).toBCF.norm_coe_le_norm x
    rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h1
    exact h1
  let ev : X → StrongDual 𝕜 A := fun x =>
    LinearMap.mkContinuous
      ({ toFun := fun a : A => (a : C₀(X, 𝕜)) x
         map_add' := fun a b => rfl
         map_smul' := fun c a => rfl } : A →ₗ[𝕜] 𝕜) 1 (fun a => hnorm a x)
  let δw : X → WeakDual 𝕜 A := fun x => StrongDual.toWeakDual (ev x)
  have hδc : Continuous δw :=
    WeakDual.continuous_of_continuous_eval (fun a => (a : C₀(X, 𝕜)).continuous)
  refine ⟨{ toFun := fun a => ⟨fun ℓ => ℓ a, WeakDual.eval_continuous a⟩
            map_add' := fun a b => by ext ℓ; exact map_add ℓ a b
            map_smul' := fun c a => by ext ℓ; exact map_smul ℓ c a }, ?_, fun a ℓ => rfl,
    Set.univ, isClosed_univ, ⟨fun x => ⟨δw x, trivial⟩, hδc.subtype_mk _⟩, fun x a => rfl, ?_⟩
  · intro a b hab
    apply Subtype.ext
    ext x
    exact congrArg (fun h : C(WeakDual 𝕜 A, 𝕜) => h (δw x)) hab
  · intro mS F μ hfin hreg _ hF
    have hB : BorelSpace (Set.univ : Set (WeakDual 𝕜 A)) := ⟨rfl⟩
    have hδm : Measurable (fun x => (⟨δw x, trivial⟩ : (Set.univ : Set (WeakDual 𝕜 A)))) :=
      (hδc.subtype_mk _).measurable
    refine ⟨μ.map (fun x => (⟨δw x, trivial⟩ : (Set.univ : Set (WeakDual 𝕜 A)))), ?_,
      fun E hE => VectorMeasure.map_apply μ hδm hE, fun a => ?_⟩
    · have hlam : Measure.InnerRegularCompactLTTop
          (Measure.map (fun x => (⟨δw x, trivial⟩ : (Set.univ : Set (WeakDual 𝕜 A)))) μ.variation) :=
        Measure.InnerRegularCompactLTTop.map_of_continuous (hδc.subtype_mk _)
      have hir : Measure.InnerRegularCompactLTTop
          (μ.map (fun x => (⟨δw x, trivial⟩ : (Set.univ : Set (WeakDual 𝕜 A))))).variation := by
        constructor
        rintro E ⟨hE, -⟩ r hr
        have hε : (μ.map (fun x => (⟨δw x, trivial⟩ : (Set.univ : Set (WeakDual 𝕜 A))))).variation E
            - r ≠ 0 := by
          rw [Ne, tsub_eq_zero_iff_le]; exact not_le.2 hr
        obtain ⟨K, hKE, hK, hlt⟩ := hE.exists_isCompact_lt_add
          (μ := Measure.map (fun x => (⟨δw x, trivial⟩ : (Set.univ : Set (WeakDual 𝕜 A))))
            μ.variation) (measure_ne_top _ _) hε
        refine ⟨K, hKE, hK, ?_⟩
        have hKm : MeasurableSet K := hK.isClosed.measurableSet
        have h1 := VectorMeasure.variation_map_le
          (μ := μ) (φ := fun x => (⟨δw x, trivial⟩ : (Set.univ : Set (WeakDual 𝕜 A)))) (E \ K)
        rw [measure_sdiff hKE hKm.nullMeasurableSet (measure_ne_top _ _),
          measure_sdiff hKE hKm.nullMeasurableSet (measure_ne_top _ _)] at h1
        have h2 := ENNReal.sub_lt_of_lt_add (measure_mono hKE) (by rwa [add_comm] at hlt)
        exact lt_of_tsub_lt_tsub_left (lt_of_le_of_lt h1 h2)
      infer_instance
    · rw [hF a]
      symm
      refine VectorMeasure.integral_map (μ := μ) (B := ContinuousLinearMap.mul ℝ 𝕜) hδm
        (f := fun s : (Set.univ : Set (WeakDual 𝕜 A)) => s.val a) ?_ ?_
      · exact ((WeakDual.eval_continuous a).comp continuous_subtype_val).aestronglyMeasurable
      · show MeasureTheory.Integrable (fun x => (a : C₀(X, 𝕜)) x) μ.variation
        exact MeasureTheory.Integrable.of_bound
          (a : C₀(X, 𝕜)).continuous.aestronglyMeasurable (1 * ‖a‖)
          (Filter.Eventually.of_forall (hnorm a))

theorem OMA.solution : type_of% @OMA.S_mo_311851.main := OMA.W258.aux
