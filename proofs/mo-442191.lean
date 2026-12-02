import OMAStatements.S_mo_442191
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442191.main := by
  classical
  intro X _ _
  let φ : Set X → Bool := fun A => decide (A ∈ Filter.hyperfilter X)
  refine ⟨TopologicalSpace.induced φ inferInstance, ?_, ?_⟩
  · intro h
    have ho : @IsOpen _ (TopologicalSpace.induced φ inferInstance) (φ ⁻¹' {true}) :=
      isOpen_induced (isOpen_discrete _)
    rw [h, TopologicalSpace.isOpen_top_iff] at ho
    rcases ho with h0 | h1
    · have : (Set.univ : Set X) ∈ φ ⁻¹' {true} := by
        simp only [φ, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq]
        exact (show Set.univ ∈ ((Filter.hyperfilter X : Filter X)) from Filter.univ_mem)
      rw [h0] at this
      exact this
    · have : (∅ : Set X) ∈ φ ⁻¹' {true} := by rw [h1]; trivial
      simp [φ] at this
  · let _ : TopologicalSpace (Set X) := TopologicalSpace.induced φ inferInstance
    have hφ : Continuous φ := continuous_induced_dom
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply continuous_induced_rng.2
      have : (φ ∘ fun x : X => ({x} : Set X)) = fun _ => false := by
        funext x
        simp [φ, Filter.notMem_hyperfilter_of_finite (Set.finite_singleton x)]
      rw [this]; exact continuous_const
    · apply continuous_induced_rng.2
      have : (φ ∘ fun ab : Set X × Set X => ab.1 ∪ ab.2) =
          (fun p : Bool × Bool => p.1 || p.2) ∘ (fun ab => (φ ab.1, φ ab.2)) := by
        funext ab
        simp [φ, Ultrafilter.union_mem_iff]
      rw [this]
      exact continuous_of_discreteTopology.comp
        ((hφ.comp continuous_fst).prodMk (hφ.comp continuous_snd))
    · apply continuous_induced_rng.2
      have : (φ ∘ fun ab : Set X × Set X => ab.1 ∩ ab.2) =
          (fun p : Bool × Bool => p.1 && p.2) ∘ (fun ab => (φ ab.1, φ ab.2)) := by
        funext ab
        simp only [φ, Function.comp_apply, ← Ultrafilter.mem_coe, Filter.inter_mem_iff, Bool.decide_and]
      rw [this]
      exact continuous_of_discreteTopology.comp
        ((hφ.comp continuous_fst).prodMk (hφ.comp continuous_snd))
    · apply continuous_induced_rng.2
      have : (φ ∘ fun ab : Set X × Set X => ab.1 \ ab.2) =
          (fun p : Bool × Bool => p.1 && !p.2) ∘ (fun ab => (φ ab.1, φ ab.2)) := by
        funext ab
        have key : ∀ A B : Set X, A ∩ B ∈ Filter.hyperfilter X ↔
            A ∈ Filter.hyperfilter X ∧ B ∈ Filter.hyperfilter X := fun A B =>
          Filter.inter_mem_iff (f := ((Filter.hyperfilter X : Filter X)))
        have e : ab.1 \ ab.2 = ab.1 ∩ ab.2ᶜ := rfl
        simp only [φ, Function.comp_apply, e]
        by_cases hA : ab.1 ∈ Filter.hyperfilter X <;>
          by_cases hB : ab.2 ∈ Filter.hyperfilter X <;>
          simp [key, hA, hB, Ultrafilter.compl_mem_iff_notMem]
      rw [this]
      exact continuous_of_discreteTopology.comp
        ((hφ.comp continuous_fst).prodMk (hφ.comp continuous_snd))
