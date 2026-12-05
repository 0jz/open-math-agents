import OMAStatements.S_arxiv_1905_00383
import Mathlib

open MeasureTheory Set in
lemma OMA.aux_ind {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω) (E S : Set Ω)
    (hE : MeasurableSet E) (φ ψ : Ω → ℝ) (h : φ =ᵐ[μ] E.indicator ψ) :
    ∫ x in S, φ x ∂μ = ∫ x in S ∩ E, φ x ∂μ := by
  have h1 : ∫ x in S, φ x ∂μ = ∫ x in S, E.indicator ψ x ∂μ :=
    integral_congr_ae (ae_restrict_of_ae h)
  have h2 : ∫ x in S ∩ E, φ x ∂μ = ∫ x in S ∩ E, E.indicator ψ x ∂μ :=
    integral_congr_ae (ae_restrict_of_ae h)
  rw [h1, h2, setIntegral_indicator hE, setIntegral_indicator hE, Set.inter_assoc, Set.inter_self]

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00383.main := by
  intro Ω m₀ μ _ F G E A H hF hG hE hH hAF hAG hS f
  have hG' : G ⊔ MeasurableSpace.generateFrom {E} ≤ m₀ :=
    sup_le hG (MeasurableSpace.generateFrom_le (by
      intro t ht; rw [Set.mem_singleton_iff] at ht; rw [ht]; exact hE))
  have hEG' : MeasurableSet[G ⊔ MeasurableSpace.generateFrom {E}] E :=
    (le_sup_right : _ ≤ G ⊔ MeasurableSpace.generateFrom {E}) _
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton E))
  have hfint : Integrable f μ := (integrable_const (1:ℝ)).indicator (hH.inter hE)
  have hfE : f = E.indicator (H.indicator (fun _ => (1:ℝ))) := by
    show (H ∩ E).indicator (fun _ => (1:ℝ)) = _
    rw [Set.indicator_indicator, Set.inter_comm]
  have hhint : Integrable (H.indicator (fun _ : Ω => (1:ℝ))) μ :=
    (integrable_const (1:ℝ)).indicator hH
  have hgE : μ[f | G ⊔ MeasurableSpace.generateFrom {E}] =ᵐ[μ]
      E.indicator (μ[H.indicator (fun _ => (1:ℝ)) | G ⊔ MeasurableSpace.generateFrom {E}]) := by
    rw [hfE]; exact condExp_indicator hhint hEG'
  have key : μ[f | F] =ᵐ[μ] μ[μ[f | G ⊔ MeasurableSpace.generateFrom {E}] | F] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hF integrable_condExp
    · intro s _ _; exact integrable_condExp.integrableOn
    · intro s hs _
      rw [setIntegral_condExp hF hfint hs, OMA.aux_ind (m₀ := m₀) μ E s hE _ _ hgE,
        setIntegral_condExp hG' hfint (hS s hs),
        ← OMA.aux_ind (m₀ := m₀) μ E s hE f (H.indicator (fun _ => (1:ℝ))) (Filter.EventuallyEq.of_eq hfE)]
    · exact stronglyMeasurable_condExp.aestronglyMeasurable
  filter_upwards [key] with x hx
  by_cases hxA : x ∈ A <;> simp [Set.indicator, hxA, hx]
