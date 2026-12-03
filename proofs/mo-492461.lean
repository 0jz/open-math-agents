import OMAStatements.S_mo_492461
import Mathlib

namespace OMA.W256

open Set MeasureTheory Filter
open scoped ENNReal Topology
open OMA.S_mo_492461

theorem aux492 : type_of% @OMA.S_mo_492461.main := by
  intro n hn U hUo hUb hLip hfin f F c ε hc hε hf hTr hMar
  have := hfin
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  obtain ⟨hF2, hFt⟩ := hTr
  have hG2 : MemLp (fun x => max (F x) (c+ε)) 2 (surface U) :=
    hF2.sup (memLp_const (c+ε))
  refine ⟨⟨hG2, ?_⟩, ?_⟩
  · filter_upwards [hFt] with x hx δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hx δ hδ)
      (fun r => bot_le) (fun r => ?_)
    apply ENNReal.div_le_div_right
    apply measure_mono
    intro y hy
    refine ⟨hy.1, ?_⟩
    have h2 := hy.2
    simp only [Set.mem_ofPred_eq] at h2 ⊢
    exact lt_of_lt_of_le h2 (abs_max_sub_max_le_abs _ _ _)
  · constructor
    · intro hAll
      have h1 : H1 U (fun _ => (1:ℝ)) := by
        refine ⟨fun _ => 1, Filter.EventuallyEq.rfl, memLp_const 1, fun i => ?_⟩
        refine ⟨?_, ?_⟩
        · simp only [deriv_const]
          exact memLp_const 0
        · refine Filter.Eventually.of_forall fun x a b _ => ?_
          exact (LipschitzWith.const (1:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
      have hT1 : Trace U (fun _ => (1:ℝ)) (fun _ => 1) := by
        refine ⟨memLp_const 1, Filter.Eventually.of_forall fun x δ hδ => ?_⟩
        have : ∀ r : ℝ, volume ((U ∩ Metric.ball x r) ∩ {y : E n | δ < |(1:ℝ) - 1|}) /
            volume (U ∩ Metric.ball x r) = 0 := by
          intro r
          have : {y : E n | δ < |(1:ℝ) - 1|} = ∅ := by
            ext y; simp [hδ.le]
          rw [this]; simp
        simp only [this]
        exact tendsto_const_nhds
      have h3 := hAll _ _ h1 hT1
      simp only [mul_one] at h3
      have hFi : Integrable F (surface U) := hF2.integrable (by norm_num)
      have hGi : Integrable (fun x => max (F x) (c+ε)) (surface U) := hG2.integrable (by norm_num)
      have hnn : ∀ x, 0 ≤ max (F x) (c+ε) - F x := fun x => sub_nonneg.2 (le_max_left _ _)
      have h0 : ∫ x, (max (F x) (c+ε) - F x) ∂surface U = 0 :=
        le_antisymm (by rw [integral_sub hGi hFi]; linarith) (integral_nonneg hnn)
      have h4 := (integral_eq_zero_iff_of_nonneg hnn (hGi.sub hFi)).1 h0
      filter_upwards [h4] with x hx
      have h5 : max (F x) (c+ε) = F x := by
        have : max (F x) (c+ε) - F x = 0 := hx
        linarith
      exact h5 ▸ le_max_right _ _
    · intro hae h H hh hH
      apply le_of_eq
      apply integral_congr_ae
      filter_upwards [hae] with x hx
      simp [max_eq_left hx]

end OMA.W256

theorem OMA.solution : type_of% @OMA.S_mo_492461.main := OMA.W256.aux492
