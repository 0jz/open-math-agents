import OMAStatements.S_mo_85040
import Mathlib

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_85040.main := by
  classical
  constructor
  · intro G _ _ _ f
    apply and_congr_right
    intro _
    constructor
    · intro h S
      let r : (G → G) → (S → G) := fun g x => g x
      have hr : Continuous r := continuous_pi fun x => continuous_apply (x : G)
      apply map_mem_closure hr h
      rintro _ ⟨n, rfl⟩
      exact ⟨n, rfl⟩
    · intro h
      rw [mem_closure_iff_nhds]
      intro U hU
      rw [nhds_pi, Filter.mem_pi] at hU
      obtain ⟨I, hi, V, hv, hsub⟩ := hU
      let S := hi.toFinset
      have hm : univ.pi (fun x : S => V x) ∈ 𝓝 (fun x : S => f x) := by
        rw [nhds_pi, Filter.mem_pi]
        exact ⟨univ, Set.toFinite _, _, fun x => hv x, Subset.rfl⟩
      obtain ⟨_, hbox, n, rfl⟩ := mem_closure_iff_nhds.mp (h S) _ hm
      refine ⟨_, hsub ?_, ⟨n, rfl⟩⟩
      intro x hx
      exact hbox (i := ⟨x, hi.mem_toFinset.mpr hx⟩) trivial
  · intro G _ _ _ Y _ k
    exact continuous_induced_rng.trans continuous_pi_iff
