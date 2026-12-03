import OMAStatements.S_arxiv_2410_04443
import Mathlib

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace OMA.S_arxiv_2410_04443

private lemma observationLaw_slope_zero (h u₀ : ℝ) (p : Parameters) (hs : p.slope = 0) :
    observationLaw h u₀ p =
      (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 (p.observationSD ^ 2))).map
        (fun w n => p.intercept + w n) := by
  have hobs : observations h p = (fun w n => p.intercept + w n) ∘ (Prod.snd ∘ Prod.snd) := by
    ext z n
    simp [observations, hs]
  have hmeas_add : Measurable (fun w : ℕ → ℝ => fun n => p.intercept + w n) :=
    measurable_pi_lambda _ fun n => measurable_const.add (measurable_pi_apply n)
  have hmeas_proj : Measurable (Prod.snd ∘ Prod.snd : Paths → ℕ → ℝ) :=
    measurable_snd.comp measurable_snd
  unfold observationLaw pathMeasure
  rw [hobs, ← Measure.map_map hmeas_add hmeas_proj]
  congr 1
  rw [← Measure.map_map measurable_snd measurable_snd]
  have h1 : Measure.map Prod.snd ((gaussianReal (drift h p u₀) (p.stateSD ^ 2)).prod
      ((Measure.infinitePi fun _ : ℕ => gaussianReal 0 (p.stateSD ^ 2)).prod
        (Measure.infinitePi fun _ : ℕ => gaussianReal 0 (p.observationSD ^ 2)))) =
      (Measure.infinitePi fun _ : ℕ => gaussianReal 0 (p.stateSD ^ 2)).prod
        (Measure.infinitePi fun _ : ℕ => gaussianReal 0 (p.observationSD ^ 2)) := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  rw [h1, Measure.map_snd_prod, measure_univ, one_smul]

end OMA.S_arxiv_2410_04443

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_04443.main) := by
  intro H
  let p₁ : OMA.S_arxiv_2410_04443.Parameters := ⟨0, 1, 0, 0, 1, 1⟩
  let p₂ : OMA.S_arxiv_2410_04443.Parameters := ⟨1, 1, 0, 0, 1, 1⟩
  have hp₁ : p₁.Admissible := ⟨by norm_num, by norm_num, by norm_num⟩
  have hp₂ : p₂.Admissible := ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨estimate, hcons⟩ := H 1 1 (by norm_num) (by norm_num) p₁ hp₁
  have hae₁ := hcons p₁ hp₁
  have hae₂ := hcons p₂ hp₂
  have hlaw : OMA.S_arxiv_2410_04443.observationLaw 1 1 p₁ =
      OMA.S_arxiv_2410_04443.observationLaw 1 1 p₂ := by
    rw [OMA.S_arxiv_2410_04443.observationLaw_slope_zero 1 1 p₁ rfl,
      OMA.S_arxiv_2410_04443.observationLaw_slope_zero 1 1 p₂ rfl]
  rw [← hlaw] at hae₂
  have hmeas_add : Measurable (fun w : ℕ → ℝ => fun n => p₁.intercept + w n) :=
    measurable_pi_lambda _ fun n => measurable_const.add (measurable_pi_apply n)
  have hprob : MeasureTheory.IsProbabilityMeasure (OMA.S_arxiv_2410_04443.observationLaw 1 1 p₁) :=
    ⟨by
      rw [OMA.S_arxiv_2410_04443.observationLaw_slope_zero 1 1 p₁ rfl,
        MeasureTheory.Measure.map_apply hmeas_add MeasurableSet.univ, Set.preimage_univ,
        MeasureTheory.measure_univ]⟩
  have hboth := hae₁.and hae₂
  obtain ⟨y, ⟨-, ht₁⟩, ⟨-, ht₂⟩⟩ := hboth.exists
  have heq : p₁.coordinates = p₂.coordinates := tendsto_nhds_unique ht₁ ht₂
  have h01 : (0 : ℝ) = 1 := congrArg Prod.fst heq
  norm_num at h01
