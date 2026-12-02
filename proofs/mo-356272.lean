import OMAStatements.S_mo_356272

theorem OMA.solution : type_of% @OMA.S_mo_356272.main := by
  intro R M _ _ _ _
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hInj I _ g
    obtain ⟨h, hh⟩ := hInj.out I.subtype Subtype.val_injective g
    exact ⟨h, hh⟩
  · intro hF r hr m
    let I : Ideal R := Ideal.span {r}
    have hIFG : I.FG := ⟨{r}, by simp [I]⟩
    have hr_mem : r ∈ I := Ideal.subset_span rfl
    let rI : I := ⟨r, hr_mem⟩
    let f₁ : R →ₗ[R] I := LinearMap.toSpanSingleton R I rI
    have hf₁_inj : Function.Injective f₁ := by
      intro s₁ s₂ hs
      have hs' : s₁ * r = s₂ * r := congrArg Subtype.val hs
      exact mul_right_cancel₀ hr hs'
    have hf₁_surj : Function.Surjective f₁ := by
      rintro ⟨x, hx⟩
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hx
      refine ⟨s, Subtype.ext ?_⟩
      change s * r = r * s
      exact mul_comm s r
    let e : R ≃ₗ[R] I := LinearEquiv.ofBijective f₁ ⟨hf₁_inj, hf₁_surj⟩
    let g : I →ₗ[R] M := (LinearMap.toSpanSingleton R M m).comp e.symm.toLinearMap
    obtain ⟨h, hh⟩ := hF I hIFG g
    refine ⟨h 1, ?_⟩
    have h1 : h r = g rI := hh rI
    have he1 : e 1 = rI := by
      apply Subtype.ext
      change (1 : R) * r = r
      exact one_mul r
    have hgr : g rI = m := by
      have : e.symm rI = 1 := by
        rw [← he1, e.symm_apply_apply]
      change (e.symm rI) • m = m
      rw [this, one_smul]
    calc
      r • h 1 = h (r • (1 : R)) := (h.map_smul r 1).symm
      _ = h r := by simp
      _ = g rI := h1
      _ = m := hgr
  · intro hPIR hD
    apply Module.Baer.injective
    intro I g
    have hgen : I = Ideal.span {Submodule.IsPrincipal.generator I} :=
      (Submodule.IsPrincipal.span_singleton_generator I).symm
    set r := Submodule.IsPrincipal.generator I
    by_cases hr : r = 0
    · refine ⟨0, fun x hx => ?_⟩
      have hx0 : x = 0 := by
        simpa [hgen, hr] using hx
      have hsub : (⟨x, hx⟩ : I) = 0 := Subtype.ext hx0
      rw [hsub, map_zero]
      rfl
    · have hr_mem : r ∈ I := by
        rw [hgen]
        exact Ideal.subset_span rfl
      obtain ⟨m, hm⟩ := hD r hr (g ⟨r, hr_mem⟩)
      refine ⟨LinearMap.toSpanSingleton R M m, fun x hx => ?_⟩
      have hx_span : x ∈ Ideal.span {r} := by
        rwa [← hgen]
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hx_span
      have hsub : (⟨r * s, hx⟩ : I) = s • ⟨r, hr_mem⟩ := by
        apply Subtype.ext
        change r * s = s * r
        exact mul_comm r s
      change (r * s) • m = g ⟨r * s, hx⟩
      rw [hsub, g.map_smul, ← hm, smul_smul, mul_comm]
