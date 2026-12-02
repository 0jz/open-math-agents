import OMAStatements.S_mo_273758

theorem OMA.solution : type_of% @OMA.S_mo_273758.main := by
  intro A H _ _ _ _ π
  constructor
  · rintro ⟨ξ, ⟨hdense, hsep⟩, huniq⟩
    have h2 : OMA.S_mo_273758.CyclicSeparating π.toAlgHom ((2 : ℂ) • ξ) := by
      refine ⟨?_, ?_⟩
      · have hrange : (Set.range fun a : A => π.toAlgHom a ((2 : ℂ) • ξ)) =
            Set.range fun a : A => π.toAlgHom a ξ := by
          ext y
          simp only [Set.mem_range]
          constructor
          · rintro ⟨a, rfl⟩
            refine ⟨(2 : ℂ) • a, ?_⟩
            simp [map_smul]
          · rintro ⟨a, rfl⟩
            refine ⟨(2 : ℂ)⁻¹ • a, ?_⟩
            simp [map_smul, smul_smul]
        rw [hrange]
        exact hdense
      · intro a ha
        apply hsep
        have : (2 : ℂ) • π.toAlgHom a ξ = 0 := by
          simpa [map_smul] using ha
        exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    have hξ2 : (2 : ℂ) • ξ = ξ := huniq _ h2
    have hξ0 : ξ = 0 := by
      have : (2 : ℂ) • ξ - ξ = 0 := sub_eq_zero.mpr hξ2
      have h1 : ((2 : ℂ) - 1) • ξ = 0 := by
        simpa [sub_smul] using this
      exact (smul_eq_zero.mp h1).resolve_left (by norm_num)
    subst hξ0
    refine ⟨⟨fun a b => ?_⟩, ⟨fun x y => ?_⟩⟩
    · have ha : a = 0 := hsep a (by simp)
      have hb : b = 0 := hsep b (by simp)
      rw [ha, hb]
    · have hsub : (Set.range fun a : A => π.toAlgHom a 0) ⊆ {(0 : H)} := by
        rintro _ ⟨a, rfl⟩
        simp
      have hd0 : Dense ({(0 : H)} : Set H) := hdense.mono hsub
      have hcl : closure ({(0 : H)} : Set H) = Set.univ := hd0.closure_eq
      have hx : x ∈ ({(0 : H)} : Set H) := by
        rw [← isClosed_singleton.closure_eq, hcl]
        trivial
      have hy : y ∈ ({(0 : H)} : Set H) := by
        rw [← isClosed_singleton.closure_eq, hcl]
        trivial
      rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  · rintro ⟨hA, hH⟩
    refine ⟨0, ⟨?_, fun a _ => Subsingleton.elim a 0⟩, fun y _ => Subsingleton.elim y 0⟩
    have hrange : (Set.range fun a : A => π.toAlgHom a 0) = Set.univ := by
      ext y
      simp only [Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨0, Subsingleton.elim _ _⟩
    rw [hrange]
    exact dense_univ
