import OMAStatements.S_mo_472679
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472679.main := by
  intro G _ _ n ρ H
  constructor
  · intro hinv
    obtain ⟨r, ⟨bas⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ (Fin n)) H
    have hr : r ≤ n := by
      have h1 := Submodule.finrank_le H
      rw [Module.finrank_eq_card_basis bas, Module.finrank_fin_fun] at h1
      simpa using h1
    obtain ⟨e⟩ : Nonempty ((Fin r → ℤ) ≃ₗ[ℤ] H) := ⟨bas.equivFun.symm⟩
    have hAinj : Function.Injective (H.subtype.comp e.toLinearMap) :=
      fun x y hxy => e.injective (Subtype.ext hxy)
    refine ⟨r, hr, H.subtype.comp e.toLinearMap, hAinj, ?_, ?_⟩
    · rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
    · intro g
      have hB : (ρ g).toLinearMap.comp (H.subtype.comp e.toLinearMap) =
          (H.subtype.comp e.toLinearMap).comp (e.symm.toLinearMap.comp
            (((ρ g).toLinearMap.restrict (hinv g)).comp e.toLinearMap)) := by
        refine LinearMap.ext (fun y => ?_)
        simp
      refine ⟨_, hB, ?_⟩
      intro B' hB'
      exact LinearMap.ext fun y =>
        hAinj ((LinearMap.congr_fun hB' y).symm.trans (LinearMap.congr_fun hB y))
  · rintro ⟨r, hr, A, hinj, hrange, hB⟩ g x hx
    subst hrange
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    obtain ⟨B, hBeq, -⟩ := hB g
    exact LinearMap.mem_range.mpr ⟨B y, (LinearMap.congr_fun hBeq y).symm⟩
