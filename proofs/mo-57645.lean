import OMAStatements.S_mo_57645
import Mathlib

theorem OMA.W258.aux.{u, v, w, z} {G : Type u} {X : Type v} {Y : Type w}
    [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableSpace Y]
    (P : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure P]
    (hact : ∀ g : G, Measurable (fun x : X => g • x))
    (I : X → Y) (hImeas : Measurable I)
    (hImax : OMA.S_mo_57645.MaximalInvariant (G := G) I)
    (hcomp : OMA.S_mo_57645.CompleteFamily (OMA.S_mo_57645.ShiftFamily (G := G) P)) :
    (∀ g h : G, MeasureTheory.Measure.map I (OMA.S_mo_57645.ShiftFamily P g) =
      MeasureTheory.Measure.map I (OMA.S_mo_57645.ShiftFamily P h)) ∧
    (∀ {Z : Type z} [MeasurableSpace Z] [StandardBorelSpace Z] (S : X → Z),
      Measurable S →
      (∀ g h : G, MeasureTheory.Measure.map S (OMA.S_mo_57645.ShiftFamily P g) =
        MeasureTheory.Measure.map S (OMA.S_mo_57645.ShiftFamily P h)) →
      ∃ F : Y → Z, Measurable F ∧ ∀ g : G, S =ᵐ[OMA.S_mo_57645.ShiftFamily P g] (F ∘ I)) := by
  have hprob : ∀ g : G, MeasureTheory.IsProbabilityMeasure (OMA.S_mo_57645.ShiftFamily P g) := by
    intro g
    exact MeasureTheory.Measure.isProbabilityMeasure_map (hact g).aemeasurable
  constructor
  · have key : ∀ g : G, MeasureTheory.Measure.map I (OMA.S_mo_57645.ShiftFamily P g) =
        MeasureTheory.Measure.map I P := by
      intro g
      unfold OMA.S_mo_57645.ShiftFamily
      rw [MeasureTheory.Measure.map_map hImeas (hact g)]
      congr 1
      funext x
      exact hImax.1 g x
    intro g h
    rw [key g, key h]
  · intro Z _ _ S hS hanc
    obtain ⟨e, he⟩ := MeasureTheory.exists_measurableEmbedding_real Z
    let f : X → ℝ := fun x => Real.arctan (e (S x))
    have hfm : Measurable f := Real.measurable_arctan.comp (he.measurable.comp hS)
    have hbd : ∀ x, ‖f x‖ ≤ Real.pi / 2 := by
      intro x
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (e (S x))],
        (Real.arctan_lt_pi_div_two _).le⟩
    have hint : ∀ g : G, MeasureTheory.Integrable f (OMA.S_mo_57645.ShiftFamily P g) := by
      intro g
      have := hprob g
      exact MeasureTheory.Integrable.of_bound hfm.aestronglyMeasurable (Real.pi / 2)
        (Filter.Eventually.of_forall hbd)
    have hval : ∀ g : G, ∫ x, f x ∂ (OMA.S_mo_57645.ShiftFamily P g) =
        ∫ z, Real.arctan (e z) ∂ (MeasureTheory.Measure.map S (OMA.S_mo_57645.ShiftFamily P g)) := by
      intro g
      exact (MeasureTheory.integral_map (f := fun z => Real.arctan (e z)) hS.aemeasurable
        (Real.measurable_arctan.comp he.measurable).aestronglyMeasurable).symm
    have hae := hcomp f (∫ x, f x ∂ (OMA.S_mo_57645.ShiftFamily P (1 : G))) hint
      (by intro g; rw [hval g, hval (1 : G), hanc g (1 : G)])
    set c := ∫ x, f x ∂ (OMA.S_mo_57645.ShiftFamily P (1 : G)) with hc
    have := hprob (1 : G)
    obtain ⟨x0, hx0⟩ := (hae (1 : G)).exists
    refine ⟨fun _ => S x0, measurable_const, ?_⟩
    intro g
    filter_upwards [hae g] with x hx
    have h1 : Real.arctan (e (S x)) = Real.arctan (e (S x0)) := by
      have a : f x = c := hx
      have b : f x0 = c := hx0
      exact a.trans b.symm
    exact he.injective (Real.arctan_injective h1)

theorem OMA.solution : type_of% @OMA.S_mo_57645.main := OMA.W258.aux
