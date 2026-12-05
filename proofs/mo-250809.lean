import OMAStatements.S_mo_250809
import Mathlib

lemma OMA.cont_eval {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (w : List (ℕ × Bool)) :
    Continuous (fun x : ℕ → H => OMA.S_mo_250809.evalWord x w) := by
  induction w with
  | nil => exact continuous_const
  | cons a t ih =>
    obtain ⟨i, b⟩ := a
    cases b
    · have e : (fun x : ℕ → H => OMA.S_mo_250809.evalWord x ((i, false) :: t))
          = fun x => x i * OMA.S_mo_250809.evalWord x t := by
        funext x; simp [OMA.S_mo_250809.evalWord]
      rw [e]
      exact (continuous_apply i).mul ih
    · have e : (fun x : ℕ → H => OMA.S_mo_250809.evalWord x ((i, true) :: t))
          = fun x => (x i)⁻¹ * OMA.S_mo_250809.evalWord x t := by
        funext x; simp [OMA.S_mo_250809.evalWord]
      rw [e]
      exact (continuous_apply i).inv.mul ih

lemma OMA.map_eval {G H : Type*} [Group G] [Group H] (f : G →* H) (x : ℕ → G)
    (w : List (ℕ × Bool)) :
    f (OMA.S_mo_250809.evalWord x w) = OMA.S_mo_250809.evalWord (fun i => f (x i)) w := by
  induction w with
  | nil => simp [OMA.S_mo_250809.evalWord]
  | cons a t ih =>
    obtain ⟨i, b⟩ := a
    cases b <;> simp [OMA.S_mo_250809.evalWord, ih]

open ProfiniteGrp.ProfiniteCompletion OMA.S_mo_250809 in
theorem OMA.solution : type_of% @OMA.S_mo_250809.main := by
  intro G words
  have hA : completedVerbal G words =
      (Subgroup.closure (wordValues words : Set (completion G))).topologicalClosure := by
    apply le_antisymm
    · unfold completedVerbal
      apply Subgroup.topologicalClosure_mono
      rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      rintro g ⟨w, hw, x, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, OMA.map_eval]
      exact Subgroup.subset_closure ⟨w, hw, _, rfl⟩
    · refine Subgroup.topologicalClosure_minimal _ ?_ (Subgroup.isClosed_topologicalClosure _)
      rw [Subgroup.closure_le]
      rintro g ⟨w, hw, y, rfl⟩
      have hd : DenseRange (Pi.map (fun _ : ℕ => etaFn G)) :=
        DenseRange.piMap (fun _ => denseRange G)
      refine hd.induction_on
        (p := fun y => evalWord y w ∈ (completedVerbal G words : Set (completion G))) y ?_ ?_
      · exact (Subgroup.isClosed_topologicalClosure _).preimage (OMA.cont_eval w)
      · intro x
        have h1 : (eta G).hom (evalWord x w) ∈ completedVerbal G words :=
          Subgroup.le_topologicalClosure _
            (Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ⟨w, hw, x, rfl⟩))
        rw [OMA.map_eval] at h1
        exact h1
  refine ⟨hA, fun e he hes => ?_⟩
  have key : ∀ e' : completion G ≃* completion G, Continuous e' →
      (completedVerbal G words).map e'.toMonoidHom ≤ completedVerbal G words := by
    intro e' he'
    rw [Subgroup.map_le_iff_le_comap]
    nth_rewrite 1 [hA]
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.closure_le]
      rintro g ⟨w, hw, y, rfl⟩
      show e'.toMonoidHom (evalWord y w) ∈ completedVerbal G words
      rw [OMA.map_eval, hA]
      exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨w, hw, _, rfl⟩)
    · exact (Subgroup.isClosed_topologicalClosure _).preimage he'
  apply le_antisymm (key e he)
  have h2 := Subgroup.map_mono (f := e.toMonoidHom) (key e.symm hes)
  rw [Subgroup.map_map] at h2
  have h3 : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id _ := by ext x; simp
  rw [h3, Subgroup.map_id] at h2
  exact h2
