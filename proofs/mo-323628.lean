import OMAStatements.S_mo_323628

namespace OMA.S_mo_323628

lemma slip_sub (α : ℝ) (u z n τ : Plane) (Au Az : Plane →L[ℝ] Plane) :
    navierSlip α (u - z) n τ (Au - Az) =
      navierSlip α u n τ Au - navierSlip α z n τ Az := by
  unfold navierSlip
  simp only [map_sub, ContinuousLinearMap.sub_apply, inner_add_left, inner_sub_left]
  ring

lemma trace_sub {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (T : Submodule ℝ (V × W))
    {u z : V} (hu : (u, 0) ∈ T) (a : W) :
    (u - z, -a) ∈ T ↔ (z, a) ∈ T := by
  constructor
  · intro h
    simpa only [Prod.sub_def, sub_sub_cancel, zero_sub, neg_neg] using T.sub_mem hu h
  · intro h
    simpa only [Prod.sub_def, zero_sub] using T.sub_mem hu h

end OMA.S_mo_323628

open OMA.S_mo_323628

theorem OMA.solution : type_of% @OMA.S_mo_323628.main := by
  intro Ω _ _ _ α _
  constructor
  · intro u z
    dsimp only
    intro x _ n τ _ _ _
    constructor
    · intro hu
      rw [inner_sub_left, hu, zero_sub]
    · intro Au Az hu hz hs
      refine ⟨hu.sub hz, ?_⟩
      rw [slip_sub, hs, zero_sub]
  · intro V N S _ _ _ _ _ _ normalTrace slipTrace u z
    dsimp only
    exact ⟨trace_sub normalTrace, trace_sub slipTrace⟩