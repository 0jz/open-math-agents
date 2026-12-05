import OMAStatements.S_mo_322915
import Mathlib

theorem OMA.aux_sub (n : ℕ) (Y : Type) [TopologicalSpace Y] [DiscreteTopology Y] (y : Y) :
    Subsingleton (HomotopyGroup (Fin (n+1)) Y y) := by
  have h : Subsingleton (GenLoop (Fin (n+1)) Y y) := by
    refine ⟨fun f g => ?_⟩
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    have hb : (fun _ => 0 : Fin (n+1) → unitInterval) ∈ Cube.boundary (Fin (n+1)) :=
      ⟨0, Or.inl rfl⟩
    have hc : PreconnectedSpace (Fin (n+1) → unitInterval) := inferInstance
    have h1 : f.1 t = f.1 (fun _ => 0) := hc.constant f.1.continuous
    have h2 : g.1 t = g.1 (fun _ => 0) := hc.constant g.1.continuous
    rw [h1, h2, f.2 _ hb, g.2 _ hb]
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with | _ f =>
  induction b using Quotient.inductionOn with | _ g =>
  rw [Subsingleton.elim f g]

theorem OMA.solution : type_of% @OMA.S_mo_322915.main := by
  refine ⟨Unit, Bool, inferInstance, inferInstance, (), true, ?_, ?_⟩
  · intro n
    haveI := OMA.aux_sub n Unit ()
    haveI := OMA.aux_sub n Bool true
    haveI : Unique (HomotopyGroup (Fin (n+1)) Unit ()) := Unique.mk' _
    haveI : Unique (HomotopyGroup (Fin (n+1)) Bool true) := Unique.mk' _
    exact ⟨MulEquiv.ofUnique⟩
  · rintro ⟨e⟩
    have hsub : Subsingleton (OMA.S_mo_322915.Classes Unit) := by
      refine ⟨fun a b => ?_⟩
      induction a using Quotient.inductionOn with | _ f =>
      induction b using Quotient.inductionOn with | _ g =>
      have : f = g := ContinuousMap.ext (fun _ => rfl)
      rw [this]
    have hne : Quotient.mk (OMA.S_mo_322915.freeRel Bool)
          (ContinuousMap.const OMA.S_mo_322915.S3 true) ≠
        Quotient.mk (OMA.S_mo_322915.freeRel Bool)
          (ContinuousMap.const OMA.S_mo_322915.S3 false) := by
      intro h
      have h' : ContinuousMap.Homotopic (ContinuousMap.const OMA.S_mo_322915.S3 true)
          (ContinuousMap.const OMA.S_mo_322915.S3 false) := Quotient.exact h
      obtain ⟨F⟩ := h'
      obtain ⟨p, hp⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).Nonempty :=
        NormedSpace.sphere_nonempty.mpr zero_le_one
      have hc : PreconnectedSpace unitInterval := inferInstance
      have hcont : Continuous (fun t : unitInterval => F (t, ⟨p, hp⟩)) :=
        (map_continuous F).comp (by fun_prop)
      have h01 : F (0, ⟨p, hp⟩) = F (1, ⟨p, hp⟩) := hc.constant hcont
      rw [F.apply_zero, F.apply_one] at h01
      simp at h01
    exact hne (e.symm.injective (Subsingleton.elim _ _))
