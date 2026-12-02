import OMAStatements.S_mo_126994

open CategoryTheory MeasureTheory
open OMA.S_mo_126994 (pushforward)

lemma OMA.commonDiracLowerBound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α} {s : Set α} (hs : MeasurableSet s) (ha : a ∈ s) (hb : b ∉ s)
    (h₀ : μ ≤ Measure.dirac a) (h₁ : μ ≤ Measure.dirac b) : μ = 0 := by
  have h₀' : μ sᶜ = 0 := by
    apply le_antisymm _ bot_le
    have h := Measure.le_iff.mp h₀ (sᶜ) hs.compl
    simpa [Measure.dirac_apply' _ hs.compl, Set.indicator_apply, ha] using h
  have h₁' : μ s = 0 := by
    apply le_antisymm _ bot_le
    have h := Measure.le_iff.mp h₁ s hs
    simpa [Measure.dirac_apply' _ hs, Set.indicator_apply, hb] using h
  apply Measure.measure_univ_eq_zero.mp
  rw [← measure_add_measure_compl hs, h₀', h₁', add_zero]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126994.main) := by
  rintro ⟨L, adj, _⟩
  let X := MeasCat.of (ULift Bool)
  let a : X := ⟨false⟩
  let b : X := ⟨true⟩
  let f : X ⟶ X := ⟨fun _ => a, measurable_const⟩
  let ν : Measure X := Measure.dirac a
  have hbelow (x : X) : L X X f ν ≤ Measure.dirac x := by
    apply (adj X X f ν (Measure.dirac x)).2
    change Measure.dirac a ≤ Measure.map (fun _ : X => a) (Measure.dirac x)
    rw [Measure.map_dirac' measurable_const x]
  have hz : L X X f ν = 0 := by
    have hs : MeasurableSet ({a} : Set X) := measurableSet_singleton a
    have ha : a ∈ ({a} : Set X) := Set.mem_singleton _
    have hb : b ∉ ({a} : Set X) := by
      intro h
      have e : b = a := Set.mem_singleton_iff.mp h
      have he : true = false := congrArg ULift.down e
      cases he
    exact OMA.commonDiracLowerBound hs ha hb (hbelow a) (hbelow b)
  have hunit := (adj X X f ν (L X X f ν)).1 le_rfl
  rw [hz] at hunit
  have hzero : pushforward f (0 : Measure X) = 0 := by
    change Measure.map (fun _ : X => a) 0 = 0
    exact Measure.map_zero _
  rw [hzero] at hunit
  have hn : ν = 0 := Measure.nonpos_iff_eq_zero'.mp hunit
  exact Measure.dirac_ne_zero hn
