import OMAStatements.S_mo_363036

theorem OMA.solution : type_of% @OMA.S_mo_363036.main := by
  refine ⟨Metric.sphere (0 : ℝ) 1, inferInstance, ⟨⟨1, by simp⟩⟩, isCompact_univ,
    fun x => ⟨-x.1, by simp⟩,
    (continuous_subtype_val.neg).subtype_mk (fun x => by simp), ?_⟩
  rintro ⟨x, hx⟩ h
  have h' : -x = x := congrArg Subtype.val h
  have : x = 0 := by linarith
  subst this
  simp at hx
