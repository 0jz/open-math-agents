import OMAStatements.S_mo_287681
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_287681.main := by
  constructor
  · have hU : OMA.S_mo_287681.holDomain (Set.univ : Set ℂ) := by
      refine ⟨isOpen_univ, isConnected_univ, ?_⟩
      intro K _ hK
      obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
      have hsub : OMA.S_mo_287681.hull Set.univ {g | DifferentiableOn ℂ g Set.univ} K
          ⊆ Metric.closedBall 0 C := by
        intro z hz
        have h1 := hz.2 id differentiableOn_id C (fun w hw => hC w hw)
        simpa using h1
      have hclosed : IsClosed
          (OMA.S_mo_287681.hull Set.univ {g | DifferentiableOn ℂ g Set.univ} K) := by
        have he : OMA.S_mo_287681.hull Set.univ {g | DifferentiableOn ℂ g Set.univ} K
            = ⋂ g ∈ {g : ℂ → ℂ | DifferentiableOn ℂ g Set.univ}, ⋂ r : ℝ,
                ⋂ (_ : ∀ w ∈ K, ‖g w‖ ≤ r), {z : ℂ | ‖g z‖ ≤ r} := by
          ext z
          simp [OMA.S_mo_287681.hull]
        rw [he]
        refine isClosed_biInter (fun g hg => isClosed_iInter (fun r => isClosed_iInter (fun _ => ?_)))
        have hgc : Continuous g := continuousOn_univ.mp (DifferentiableOn.continuousOn hg)
        exact isClosed_le (continuous_norm.comp hgc) continuous_const
      exact (isCompact_closedBall 0 C).of_isClosed_subset hclosed hsub
    refine ⟨Set.univ, fun z => z ^ 2, hU, ?_, ?_, ?_⟩
    · fun_prop
    · have hi : (fun z : ℂ => z ^ 2) '' Set.univ = Set.univ := by
        rw [Set.image_univ]
        refine Set.range_eq_univ.mpr (fun w => ?_)
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) (by norm_num)
        exact ⟨z, hz⟩
      rw [hi]
      exact hU
    · intro hinj
      have h1 : (1 : ℂ) = -1 := hinj (Set.mem_univ (1 : ℂ)) (Set.mem_univ (-1 : ℂ)) (by norm_num)
      norm_num at h1
  · intro D F G e hF hconv K hKsub hK
    subst hF
    have hK' : IsCompact (e.symm '' K) := hK.image e.symm.continuous
    have hsub' : e.symm '' K ⊆ D := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨d, hd, rfl⟩ := hKsub hw
      simpa using hd
    have himg : OMA.S_mo_287681.hull (e '' D) G K
        = e '' OMA.S_mo_287681.hull D ((fun g => g ∘ e) '' G) (e.symm '' K) := by
      ext z
      constructor
      · rintro ⟨⟨d, hd, rfl⟩, hz⟩
        refine ⟨d, ⟨hd, ?_⟩, rfl⟩
        intro g hg r hr
        obtain ⟨g', hg', rfl⟩ := hg
        exact hz g' hg' r (fun w hw => by
          have h2 := hr (e.symm w) ⟨w, hw, rfl⟩
          simpa using h2)
      · rintro ⟨d, ⟨hd, hz⟩, rfl⟩
        refine ⟨⟨d, hd, rfl⟩, ?_⟩
        intro g hg r hr
        exact hz (g ∘ e) ⟨g, hg, rfl⟩ r (by
          rintro _ ⟨w, hw, rfl⟩
          simpa using hr w hw)
    rw [himg]
    exact (hconv _ hsub' hK').image e.continuous
