import OMAStatements.S_mo_145398

open MeasureTheory Set

namespace OMA.S_mo_145398

lemma agreementDynkin (Ω : Type) [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ D : MeasurableSpace.DynkinSystem Ω, ∀ A, D.Has A ↔ (MeasurableSet A ∧ μ A = ν A) := by
  refine ⟨{ Has := fun A => MeasurableSet A ∧ μ A = ν A
            has_empty := ⟨MeasurableSet.empty, by simp⟩
            has_compl := ?_
            has_iUnion_nat := ?_ }, fun _ => Iff.rfl⟩
  · intro A hA
    refine ⟨hA.1.compl, ?_⟩
    rw [measure_compl hA.1 (measure_ne_top μ A), measure_compl hA.1 (measure_ne_top ν A),
      measure_univ, measure_univ, hA.2]
  · intro f hd hf
    have hm : ∀ n, MeasurableSet (f n) := fun n => (hf n).1
    refine ⟨MeasurableSet.iUnion hm, ?_⟩
    rw [measure_iUnion hd hm, measure_iUnion hd hm]
    simp_rw [fun n => (hf n).2]

lemma agreementFinFour (μ ν : Measure (Fin 4))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ A : Set (Fin 4), (A = ∅ ∨ A = univ ∨ A.ncard = 2) → μ A = ν A) : μ = ν := by
  classical
  have hp (i j : Fin 4) (hij : i ≠ j) :
      μ.real {i} + μ.real {j} = ν.real {i} + ν.real {j} := by
    have he : μ.real {i, j} = ν.real {i, j} :=
      congrArg ENNReal.toReal (h _ (Or.inr (Or.inr (Set.ncard_pair hij))))
    have hd : Disjoint ({i} : Set (Fin 4)) {j} := Set.disjoint_singleton.mpr hij
    simpa only [← Set.singleton_union, measureReal_union (μ := μ) hd (measurableSet_singleton j),
      measureReal_union (μ := ν) hd (measurableSet_singleton j)] using he
  have h0 : μ.real ({0} : Set (Fin 4)) = ν.real {0} := by
    linarith only [hp 0 1 (by decide), hp 0 2 (by decide), hp 1 2 (by decide)]
  have hs (i : Fin 4) : μ {i} = ν {i} := by
    apply (measureReal_eq_measureReal_iff (measure_ne_top μ _) (measure_ne_top ν _)).mp
    by_cases hi : i = 0
    · subst i
      exact h0
    · linarith only [hp i 0 hi, h0]
  apply Measure.ext
  intro A _
  have hA := Set.toFinite A
  rw [← hA.coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  simp only [hs]

end OMA.S_mo_145398

theorem OMA.solution : type_of% @OMA.S_mo_145398.main := by
  constructor
  · intro Ω _ μ ν _ _
    exact OMA.S_mo_145398.agreementDynkin Ω μ ν
  · intro μ ν _ _ h
    exact OMA.S_mo_145398.agreementFinFour μ ν h