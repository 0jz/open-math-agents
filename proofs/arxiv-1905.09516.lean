import OMAStatements.S_arxiv_1905_09516
import Mathlib

open Filter MeasureTheory OMA.S_arxiv_1905_09516
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_09516.main := by
  intro G _ _ _ _ _ _ _ μ _ φ hφ
  have anti (U V : CompactNeighborhoods G) (h : U.val ⊆ V.val) : localEntropy μ φ V.val ≤ localEntropy μ φ U.val := by
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault) <;> skip
    
    apply Eventually.of_forall
    intro n
    have sub (W : CompactNeighborhoods G) : cotrajectory φ W.val n ⊆ W.val := by
      intro x hx
      simpa using Set.mem_iInter₂.mp hx 0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    have fin (W : CompactNeighborhoods G) : μ (cotrajectory φ W.val n) ≠ ⊤ := (lt_of_le_of_lt (measure_mono (sub W)) W.property.1.measure_lt_top).ne
    have nh : cotrajectory φ U.val n ∈ 𝓝 (1:G) := by
      apply (Filter.biInter_mem (Finset.range (n+1)).finite_toSet).2
      intro i hi
      apply (hφ.iterate i).continuousAt.preimage_mem_nhds
      simpa [Function.iterate_fixed (map_one φ)] using U.property.2
    obtain ⟨s,hs,ho,hm⟩ := mem_nhds_iff.mp nh
    have pos := lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (Measure.IsOpenPosMeasure.open_pos s ho ⟨_,hm⟩ : μ s ≠ 0)) (measure_mono hs)
    apply EReal.coe_le_coe_iff.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply neg_le_neg
    apply Real.log_le_log (ENNReal.toReal_pos pos.ne' (fin U))
    apply measureReal_mono _ (fin V)
    intro x hx
    exact Set.mem_iInter₂.mpr fun i hi => h (Set.mem_iInter₂.mp hx i hi)
  refine ⟨anti, fun B hB => le_antisymm (iSup_le fun U => ?_) (iSup_le fun V => le_iSup (fun W : CompactNeighborhoods G => localEntropy μ φ W.val) V.val)⟩
  obtain ⟨V,hV,hs⟩ := hB U
  exact (anti V U hs).trans (le_iSup (fun W : B => localEntropy μ φ W.val.val) ⟨V,hV⟩)
