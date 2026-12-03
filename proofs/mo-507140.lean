import OMAStatements.S_mo_507140

open scoped ContDiff Manifold
open Manifold OMA.S_mo_507140

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507140.main) := by
  intro h
  let : ChartedSpace (E 0) (Fin 2) := ChartedSpace.ofDiscreteTopology
  let : IsManifold 𝓘(ℝ, E 0) ∞ (Fin 2) := IsManifold.of_discreteTopology _
  have hAction : SmoothAction (Equiv.Perm (Fin 2)) 0 (Fin 2) :=
    fun _ => contMDiff_of_discreteTopology
  let rho := Representation.trivial ℝ (Equiv.Perm (Fin 2)) (E 0)
  have hFraming : EquivStableFraming (Equiv.Perm (Fin 2)) 0 (Fin 2) (E 0) (E 0) rho rho := by
    refine ⟨?_, contMDiff_of_subsingleton, fun _ _ _ _ => Subsingleton.elim _ _⟩
    intro x
    haveI : Subsingleton (TangentSpace 𝓘(ℝ, E 0) x) := by
      change Subsingleton (E 0)
      infer_instance
    exact
      { toLinearEquiv := LinearEquiv.ofSubsingleton _ _
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
  obtain ⟨n, f, hf, hEquivariant⟩ :=
    h (Equiv.Perm (Fin 2)) 0 (Fin 2) hAction (E 0) (E 0) rho rho ⟨hFraming⟩
  have hSwap : Equiv.swap (0 : Fin 2) 1 • (0 : Fin 2) = 1 :=
    Equiv.swap_apply_left _ _
  have hEqual : f 1 = f 0 := by
    simpa only [hSwap, rho, Representation.trivial_apply, Prod.eta] using
      hEquivariant (Equiv.swap (0 : Fin 2) 1) 0
  exact (by decide : (1 : Fin 2) ≠ 0) (hf.isEmbedding.injective hEqual)
