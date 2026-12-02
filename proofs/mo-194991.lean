import OMAStatements.S_mo_194991

open MeasureTheory Set
open scoped Topology

lemma OMA.mo194991_simple {α β : Type*} [MeasurableSpace α]
    (g : SimpleFunc α β) (F : β → α → ℝ)
    (hF : ∀ b, Measurable (F b)) : Measurable (fun a => F (g a) a) := by
  intro s hs
  have he : (fun a => F (g a) a) ⁻¹' s =
      ⋃ b ∈ Set.range (g : α → β), ((g : α → β) ⁻¹' {b}) ∩ (F b ⁻¹' s) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro ha
      exact ⟨g a, ⟨a, rfl⟩, rfl, ha⟩
    · rintro ⟨b, _, rfl, ha⟩
      exact ha
  rw [he]
  exact g.finite_range.measurableSet_biUnion fun b _ =>
    (g.measurableSet_fiber b).inter (hF b hs)

lemma OMA.mo194991_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    [SecondCountableTopology β] [OpensMeasurableSpace β]
    {g : α → β} (hg : Measurable g) (F : β → α → ℝ)
    (hc : ∀ a, Continuous (fun b => F b a)) (hm : ∀ b, Measurable (F b)) :
    Measurable (fun a => F (g a) a) := by
  have hgS := hg.stronglyMeasurable
  refine measurable_of_tendsto_metrizable
    (f := fun n a => F (hgS.approx n a) a) (fun n => OMA.mo194991_simple (hgS.approx n) F hm) ?_
  exact tendsto_pi_nhds.mpr fun a => ((hc a).tendsto (g a)).comp (hgS.tendsto_approx a)

theorem OMA.solution : type_of% @OMA.S_mo_194991.main := by
  intro Ω m d ℱ X f hX hc hf T
  letI : MeasurableSpace Ω := ℱ T
  exact OMA.mo194991_comp (hX T) (fun x p => f x p.1 p.2)
    (fun p => hc T p.1 p.1.property p.2) (fun x => hf x T)
