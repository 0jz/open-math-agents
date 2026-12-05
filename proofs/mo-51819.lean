import OMAStatements.S_mo_51819

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_51819.main) := by
  intro h
  obtain ⟨r, hr⟩ := h.2 (ULift Bool) ⟨⟨false⟩⟩
  have hb : (⊥ : ULift Bool) < ⊤ := bot_lt_top
  have hm : r ⊥ ⊤ ⊓ ⊥ < ⊤ := by simpa only [inf_bot_eq] using hb
  exact (lt_irrefl _) ((hr (r ⊥ ⊤) ⊥ ⊤).mp hm)
