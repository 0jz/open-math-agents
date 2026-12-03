import OMAStatements.S_mo_321453
import Mathlib

open Bundle in
theorem OMA.W272.cc.{u, v, w} {B : Type u} {F : Type v} {E : Type w} [TopologicalSpace B]
    [TopologicalSpace F] [TopologicalSpace E] {proj : E → B} (ei ej : Trivialization F proj)
    (S : Set B) (hS : S ⊆ ei.baseSet ∩ ej.baseSet) :
    Continuous (fun p : ↥S × F => ei.coordChange ej p.1.1 p.2) := by
  have h1 : ContinuousOn (fun q : B × F => (ej.toOpenPartialHomeomorph (ei.toOpenPartialHomeomorph.symm q)).2)
      ((ei.baseSet ∩ ej.baseSet) ×ˢ Set.univ) := by
    refine continuous_snd.comp_continuousOn ?_
    refine ContinuousOn.comp (t := ej.source) ej.toOpenPartialHomeomorph.continuousOn ?_ ?_
    · refine ei.toOpenPartialHomeomorph.symm.continuousOn.mono ?_
      rintro ⟨b, y⟩ ⟨hb, -⟩
      show (b, y) ∈ ei.target
      rw [ei.target_eq]; exact ⟨hb.1, trivial⟩
    · rintro ⟨b, y⟩ ⟨hb, -⟩
      rw [ej.mem_source]
      have : proj (ei.toOpenPartialHomeomorph.symm (b, y)) = b := ei.proj_symm_apply' hb.1
      rw [this]; exact hb.2
  have h2 : Continuous (fun p : ↥S × F => ((p.1.1, p.2) : B × F)) := by fun_prop
  exact h1.comp_continuous h2 (fun p => ⟨hS p.1.2, trivial⟩)

open Bundle in
theorem OMA.W272.aux.{u, v, w} :
    (∀ (B : Type u) (F : Type v) (E : Type w) [TopologicalSpace B] [TopologicalSpace F]
      [TopologicalSpace E] (proj : E → B),
      (∀ b : B, ∃ e : Trivialization F proj, b ∈ e.baseSet) →
      ∀ ei ej : Trivialization F proj,
        Continuous fun x : ↥(ei.baseSet ∩ ej.baseSet) =>
          OMA.S_mo_321453.toCO (OMA.S_mo_321453.transition ei ej x.2.1 x.2.2).symm) ∧
    (∀ (B : Type u) (F : Type v) (E : Type w) [TopologicalSpace B] [TopologicalSpace F]
      [TopologicalSpace E] (proj : E → B),
      (∀ b : B, ∃ e : Trivialization F proj, b ∈ e.baseSet) →
      ∀ ei ej ek : Trivialization F proj,
        Continuous fun x : ↥(ei.baseSet ∩ ej.baseSet ∩ ek.baseSet) =>
          OMA.S_mo_321453.toCO ((OMA.S_mo_321453.transition ei ej x.2.1.1 x.2.1.2).trans
            (OMA.S_mo_321453.transition ej ek x.2.1.2 x.2.2))) := by
  constructor
  · intro B F E _ _ _ proj _ ei ej
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact OMA.W272.cc ej ei _ (fun b hb => ⟨hb.2, hb.1⟩)
  · intro B F E _ _ _ proj _ ei ej ek
    apply ContinuousMap.continuous_of_continuous_uncurry
    have h1 := OMA.W272.cc ei ej (ei.baseSet ∩ ej.baseSet ∩ ek.baseSet) (fun b hb => hb.1)
    have h2 := OMA.W272.cc ej ek (ei.baseSet ∩ ej.baseSet ∩ ek.baseSet)
      (fun b hb => ⟨hb.1.2, hb.2⟩)
    exact h2.comp (continuous_fst.prodMk h1)

theorem OMA.solution : type_of% @OMA.S_mo_321453.main := OMA.W272.aux
