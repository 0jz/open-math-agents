import OMAStatements.S_mo_140686
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_140686.main := by
  intro Ω _ P _ n k X hX hInd c
  classical
  let s := Finset.univ.filter (fun a : Fin n → Fin k => ∀ j, (Finset.univ.filter fun i => a i = j).card = c j)
  let E := fun a : Fin n → Fin k => ⋂ i, X i ⁻¹' {a i}
  have memE (ω : Ω) (a : Fin n → Fin k) : ω ∈ E a ↔ ∀ i, X i ω = a i := by simp [E]
  have hd : (↑s : Set (Fin n → Fin k)).PairwiseDisjoint E := by
    intro a _ b _ hab
    apply Set.disjoint_left.mpr
    intro ω ha hb
    exact hab (funext fun i => ((memE ω a).mp ha i).symm.trans ((memE ω b).mp hb i))
  have hm (a : Fin n → Fin k) : MeasurableSet (E a) := MeasurableSet.iInter fun i => (hX i) (measurableSet_singleton _)
  have heq : {ω | ∀ j, (Finset.univ.filter fun i => X i ω = j).card = c j} = ⋃ a ∈ s, E a := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro h
      exact ⟨fun i => X i ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, (memE _ _).mpr fun _ => rfl⟩
    · rintro ⟨a, ha, hw⟩
      have h : (fun i => X i ω) = a := funext ((memE _ _).mp hw)
      subst a
      exact (Finset.mem_filter.mp ha).2
  rw [heq, measure_biUnion_finset hd (fun a _ => hm a)]
  apply Finset.sum_congr rfl
  intro a _
  have hh := hInd.measure_inter_preimage_eq_mul Finset.univ (sets := fun i => {a i}) (fun i _ => measurableSet_singleton _)
  dsimp [E]
  norm_num [s, E, hh, heq, memE] at *
  assumption
