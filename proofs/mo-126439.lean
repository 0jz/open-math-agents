import OMAStatements.S_mo_126439
import Mathlib
open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_126439.main := by
  intro V _ G d hd hdeg
  let H : SimpleGraph (V ⊕ Fin 4) := G.sum ⊤
  refine ⟨H, ?_, ?_, ?_⟩
  · intro z
    cases z with
    | inl v =>
      rw [SimpleGraph.neighborSet_sum_inl]
      simp only [Set.ncard_image_of_injective _ Sum.inl_injective]
      exact hdeg v
    | inr v =>
      rw [SimpleGraph.neighborSet_sum_inr]
      simp only [Set.ncard_image_of_injective _ Sum.inr_injective]
      have hv : ({v}ᶜ : Set (Fin 4)).ncard = 3 := by
        rw [Set.ncard_compl]
        simp
      simpa [SimpleGraph.neighborSet_top, hv] using hd
  · refine ⟨Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num
      exact not_eq_of_beq_eq_false rfl
    all_goals simp [H] <;> norm_num <;> omega
  · intro k C hC
    let D : Finset (V ⊕ Fin 4) := C.map ⟨Sum.inl, Sum.inl_injective⟩
    refine ⟨D, by simp [D], ?_⟩
    intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := (by simpa [D] using hu : ∃ x ∈ C, Sum.inl x = u)
    obtain ⟨y, hy, rfl⟩ := (by simpa [D] using hv : ∃ y ∈ C, Sum.inl y = v)
    have hxy : x ≠ y := by intro h; apply huv; simp [h]
    obtain ⟨w, hw⟩ := hC x hx y hy hxy
    let f : G →g H := ⟨Sum.inl, fun h => h⟩
    exact ⟨w.map f, (SimpleGraph.Walk.length_map f w).le.trans hw⟩
