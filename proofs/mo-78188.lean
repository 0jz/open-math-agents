import OMAStatements.S_mo_78188
import Mathlib

open Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78188.main) := by
  intro h
  let w : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]
  let φ : ℝ → Fin 3 → ℝ := fun t => ![Real.pi / 2 + t, Real.pi / 2, Real.pi / 2 - t]
  have hφ0 : φ 0 = fun _ => Real.pi / 2 := by
    funext k; fin_cases k <;> simp [φ]
  have key : ∀ t, OMA.S_mo_78188.rotations 3 3 w (φ t) =
      OMA.S_mo_78188.rotations 3 3 w (φ 0) := by
    intro t
    funext x k
    have h1 := Real.sin_sq_add_cos_sq t
    fin_cases k <;>
      simp [OMA.S_mo_78188.rotations, OMA.S_mo_78188.givens, List.ofFn_succ, w, φ,
        Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub] <;>
      first
        | linear_combination (x 2) * h1
        | linear_combination (x 1) * h1
        | linear_combination (-x 1) * h1

  apply h 3 3 (by norm_num) (by decide) w (by decide) (by decide) (φ 0)
  · intro t; rw [hφ0]; simp only
    constructor
    · exact (ne_of_gt (by positivity))
    · intro he; linarith [Real.pi_pos]
  · intro U hU
    have hc : Continuous φ := by
      refine continuous_pi fun k => ?_
      fin_cases k <;> simp [φ] <;> fun_prop
    have hT : Tendsto φ (𝓝[≠] (0:ℝ)) (𝓝 (φ 0)) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[≠] (0:ℝ), φ t ∈ U ∧ t ≠ 0 :=
      (hT.eventually_mem hU).and self_mem_nhdsWithin
    obtain ⟨t, ht, ht0⟩ := hev.exists
    refine ⟨φ t, ht, ?_, key t⟩
    intro he
    have := congrFun he 0
    simp [φ] at this
    exact ht0 this
