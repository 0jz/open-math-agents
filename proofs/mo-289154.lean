import OMAStatements.S_mo_289154
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_289154.main := by
  intro 𝕜 _ E _ _ _ _ _ _ _ _ _
  constructor
  · intro h F _ _ f hf
    have hgraph : {p : E × F | f p.1 = p.2}
        = ⋂ φ : StrongDual 𝕜 F, {p : E × F | φ (f p.1) = φ p.2} := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro hp φ
        rw [hp]
      · intro hp
        exact (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr hp
    rw [hgraph]
    refine isClosed_iInter (fun φ => ?_)
    have hφf : Continuous ((φ : F →ₗ[𝕜] 𝕜).comp f) := by
      apply h
      intro s hs
      have hb := (hf s hs).image φ
      rw [LinearMap.coe_comp, Set.image_comp]
      exact hb
    exact isClosed_eq (hφf.comp continuous_fst) (φ.continuous.comp continuous_snd)
  · intro h f hf
    have hcl := h 𝕜 f hf
    apply LinearMap.continuous_of_isClosed_ker
    have hk : (LinearMap.ker f : Set E)
        = (fun x : E => (x, (0 : 𝕜))) ⁻¹' {p : E × 𝕜 | f p.1 = p.2} := by
      ext x
      simp
    rw [hk]
    exact hcl.preimage (continuous_id.prodMk continuous_const)
