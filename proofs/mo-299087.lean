import OMAStatements.S_mo_299087
import Mathlib

open OMA.S_mo_299087 in
noncomputable def OMA.om0 : V [⋀^Fin 2]→L[ℂ] ℂ :=
  { toFun := fun m => (m 0).1 * (m 1).2 - (m 0).2 * (m 1).1
    map_update_add' := by
      intro _ m i x y
      fin_cases i <;> simp <;> ring
    map_update_smul' := by
      intro _ m i c x
      fin_cases i <;> simp <;> ring
    cont := by fun_prop
    map_eq_zero_of_eq' := by
      intro v i j h hij
      fin_cases i <;> fin_cases j <;> simp_all <;> ring }

open OMA.S_mo_299087 in
theorem OMA.solution : type_of% @OMA.S_mo_299087.main := by
  refine ⟨Metric.isOpen_ball.prod Metric.isOpen_ball, ⟨(0, 0), by simp [X, disk]⟩,
    fun _ => OMA.om0, fun p v w => rfl, differentiable_const _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    have h0 : fderiv ℂ (fun _ : V => OMA.om0) p = 0 := by simp
    rw [extDeriv, h0]
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · intro p v h
    have h1 : v.1 * (1 : ℂ) - v.2 * (0 : ℂ) = 0 := h (0, 1)
    have h2 : v.1 * (0 : ℂ) - v.2 * (1 : ℂ) = 0 := h (1, 0)
    simp at h1 h2
    exact Prod.ext h1 h2
  · intro a ha
    ext ⟨x, y⟩
    simp only [X, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, hy⟩, rfl⟩
      exact ⟨y, hy, rfl, rfl⟩
    · rintro ⟨z, hz, rfl, rfl⟩
      exact ⟨⟨ha, hz⟩, rfl⟩
  · intro a z
    exact hasFDerivAt_prodMk_right a z
  · intro p
    exact hasFDerivAt_fst
  · intro p _ v
    constructor
    · intro h
      have h1 : v.1 * (1 : ℂ) - v.2 * (0 : ℂ) = 0 := h (0, 1) rfl
      simpa using h1
    · intro hv w hw
      show v.1 * w.2 - v.2 * w.1 = 0
      simp [hv, hw]
  · intro f hf hr z
    exact hf.apply_eq_apply_of_bounded
      ((Metric.isBounded_ball.prod Metric.isBounded_ball).subset hr) z 0
