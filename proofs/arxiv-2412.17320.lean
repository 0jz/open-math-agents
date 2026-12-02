import OMAStatements.S_arxiv_2412_17320
import Mathlib

theorem OMA.S_arxiv_2412_17320.memCore {G R : Type} [Group G] [CommRing R]
    (ρ : G →* (R ≃+* R)) (I : Ideal R) (x : R) :
    x ∈ OMA.S_arxiv_2412_17320.orbitCore ρ I ↔ ∀ g : G, ρ g x ∈ I := by
  unfold OMA.S_arxiv_2412_17320.orbitCore
  simp [Ideal.mem_comap]

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17320.main := by
  intro G R _ _ ρ I
  have hm := OMA.S_arxiv_2412_17320.memCore ρ I
  have hst : OMA.S_arxiv_2412_17320.Stable ρ (OMA.S_arxiv_2412_17320.orbitCore ρ I) := by
    intro g x hx
    rw [hm] at hx ⊢
    intro h
    have := hx (h * g)
    rw [map_mul] at this
    exact this
  have hle : OMA.S_arxiv_2412_17320.orbitCore ρ I ≤ I := by
    intro x hx
    have := (hm x).1 hx 1
    simpa using this
  have hsub : ∀ J : Ideal R, J ≤ I → OMA.S_arxiv_2412_17320.Stable ρ J →
      J ≤ OMA.S_arxiv_2412_17320.orbitCore ρ I := by
    intro J hJ hs x hx
    rw [hm]
    intro g
    exact hJ (hs g x hx)
  refine ⟨hst, ?_, ?_, ?_⟩
  · apply le_antisymm
    · intro x hx
      have := (OMA.S_arxiv_2412_17320.memCore ρ _ x).1 hx 1
      simpa using this
    · intro x hx
      rw [OMA.S_arxiv_2412_17320.memCore]
      intro g
      exact hst g x hx
  · apply le_antisymm
    · exact le_sSup ⟨hle, hst⟩
    · exact sSup_le (fun J hJ => hsub J hJ.1 hJ.2)
  · intro hI x hx
    obtain ⟨n, hn⟩ := hx
    rw [hm] at hn ⊢
    intro g
    apply hI
    refine ⟨n, ?_⟩
    have := hn g
    rw [map_pow] at this
    exact this
