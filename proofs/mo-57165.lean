import OMAStatements.S_mo_57165

open Metric Manifold Filter Topology

namespace OMA.X_mo_57165

open OMA.S_mo_57165

variable {n : ℕ}

theorem grad_ne {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (p : EuclideanSpace ℝ (Fin (n + 1)))
    (h : fderiv ℝ F p ≠ 0) : gradient F p ≠ 0 := by
  intro hg
  apply h
  unfold gradient at hg
  simpa using hg

theorem gauss_mem {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (h : gradient F p ≠ 0) : gauss F p ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  have h' : ‖gradient F p‖ ≠ 0 := norm_ne_zero_iff.mpr h
  simp [gauss, norm_smul, h']

theorem kerD_eq {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {p : EuclideanSpace ℝ (Fin (n + 1))} :
    kerD F p = (ℝ ∙ gradient F p)ᗮ := by
  ext x
  simp [kerD, Submodule.mem_orthogonal_singleton_iff_inner_right, gradient,
    InnerProductSpace.toDual_symm_apply]

theorem span_gauss {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (h : gradient F p ≠ 0) : (ℝ ∙ gauss F p) = (ℝ ∙ gradient F p) := by
  unfold gauss
  exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.mpr h))) _

theorem sphereTangent_eq {q : EuclideanSpace ℝ (Fin (n + 1))}
    (hq : q ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereTangent q = (ℝ ∙ q)ᗮ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  unfold sphereTangent
  rw [dif_pos hq]
  exact range_mvfderiv_subtypeVal (⟨q, hq⟩ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

theorem cone_sub {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hF : Differentiable ℝ F) (hp : F p = 0) :
    tangentConeAt ℝ {x | F x = 0} p ⊆ (kerD F p : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  intro y hy
  have h1 : HasFDerivWithinAt F (fderiv ℝ F p) {x | F x = 0} p :=
    (hF p).hasFDerivAt.hasFDerivWithinAt
  have h2 : HasFDerivWithinAt F (0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) {x | F x = 0} p :=
    (hasFDerivWithinAt_const (0 : ℝ) p _).congr (fun x hx => hx) hp
  have := h1.unique_on h2 hy
  simpa [kerD] using this

theorem sub_cone {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hF : ContDiff ℝ 2 F) (hp : F p = 0) (hne : fderiv ℝ F p ≠ 0) :
    (kerD F p : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ tangentConeAt ℝ {x | F x = 0} p := by
  intro y hy
  have hf : HasStrictFDerivAt F (fderiv ℝ F p) p := hF.contDiffAt.hasStrictFDerivAt (by norm_num)
  have hf' : (fderiv ℝ F p).range = ⊤ := by
    obtain ⟨x, hx⟩ : ∃ x, fderiv ℝ F p x ≠ 0 := by
      by_contra h
      exact hne (ContinuousLinearMap.ext (not_exists_not.mp h))
    rw [eq_top_iff]
    rintro z -
    exact ⟨(z / fderiv ℝ F p x) • x, by simp [hx]⟩
  set g := hf.implicitFunction F (fderiv ℝ F p) hf' (F p) with hgdef
  have hy' : y ∈ (fderiv ℝ F p).ker := hy
  set w : (fderiv ℝ F p).ker := ⟨y, hy'⟩ with hw
  have hd : HasDerivAt (fun t : ℝ => g (t • w)) y 0 := by
    have hg := (hf.to_implicitFunction hf').hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have h3 : HasFDerivAt g (fderiv ℝ F p).ker.subtypeL ((0 : ℝ) • w) := by
      simpa using hg
    exact h3.comp_hasDerivAt (0 : ℝ) h2
  have hg0 : g 0 = p := hf.implicitFunction_apply_image hf'
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), F (g (t • w)) = F p := by
    have h1 := hf.map_implicitFunction_eq hf'
    have ht : Tendsto (fun t : ℝ => (F p, t • w)) (𝓝[≠] 0) (𝓝 (F p, 0)) := by
      refine (tendsto_const_nhds.prodMk_nhds ?_)
      have : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 ((0 : ℝ) • w)) :=
        (continuous_id.smul continuous_const).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact ht.eventually h1
  have hcont : Tendsto (fun t : ℝ => g (t • w)) (𝓝 0) (𝓝 p) := by
    have := hd.continuousAt.tendsto
    simpa [hg0] using this
  refine mem_tangentConeAt_of_seq (𝓝[≠] (0 : ℝ)) (fun t => t⁻¹) (fun t => g (t • w) - p)
    ?_ ?_ ?_
  · have := (hcont.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).sub_const p
    simpa using this
  · filter_upwards [hev] with t ht
    simp [ht, hp]
  · rw [hasDerivAt_iff_tendsto_slope_zero] at hd
    simpa [hg0] using hd

theorem gauss_diff {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hF : ContDiff ℝ 2 F) (h : gradient F p ≠ 0) : DifferentiableAt ℝ (gauss F) p := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have h2 : DifferentiableAt ℝ (gradient F) p := by
    have : gradient F = fun x => (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ F x) := by
      funext x
      rfl
    rw [this]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.toContinuousLinearEquiv
      |>.differentiableAt).comp p ((h1.differentiable (by norm_num)) p)
  have h3 : DifferentiableAt ℝ (fun x => ‖gradient F x‖) p := h2.norm ℝ h
  have h4 : DifferentiableAt ℝ (fun x => ‖gradient F x‖⁻¹) p :=
    h3.inv (norm_ne_zero_iff.mpr h)
  exact h4.smul h2

theorem proj_congr {K1 K2 : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    [K1.HasOrthogonalProjection] [K2.HasOrthogonalProjection] (h : K1 = K2)
    (v : EuclideanSpace ℝ (Fin (n + 1))) : K1.starProjection v = K2.starProjection v := by
  subst h
  rfl

end OMA.X_mo_57165

open OMA.X_mo_57165 in
theorem OMA.solution : type_of% @OMA.S_mo_57165.main := by
  intro n F hF hreg
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have part1 : ∀ p, F p = 0 →
      tangentConeAt ℝ {x | F x = 0} p =
        (OMA.S_mo_57165.kerD F p : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      OMA.S_mo_57165.kerD F p = OMA.S_mo_57165.sphereTangent (OMA.S_mo_57165.gauss F p) := by
    intro p hp
    have hg := grad_ne p (hreg p hp)
    refine ⟨Set.Subset.antisymm (cone_sub hF1 hp) (sub_cone hF hp (hreg p hp)), ?_⟩
    rw [kerD_eq, sphereTangent_eq (gauss_mem hg), span_gauss hg]
  refine ⟨part1, ?_⟩
  intro W hW _ p hp X _
  rw [fderiv_comp p (hW _) (gauss_diff hF (grad_ne p (hreg p hp)))]
  exact proj_congr (part1 p hp).2 _
