import OMAStatements.S_mo_248720
import Mathlib

open OMA.S_mo_248720 MulAction
open scoped Manifold ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248720.main) := by
  intro hmain
  let e0 : Unit ≃ₜ EuclideanSpace ℝ (Fin 0) :=
    { toFun := fun _ => 0
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  let csG : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Unit :=
    e0.toOpenPartialHomeomorph.singletonChartedSpace rfl
  have hgpG : HasGroupoid Unit (contDiffGroupoid ∞ (𝓡 0)) := by
    refine ⟨fun {e₁ e₂} h₁ h₂ => ?_⟩
    have he1 : e₁ = e0.toOpenPartialHomeomorph := Set.mem_singleton_iff.mp h₁
    have he2 : e₂ = e0.toOpenPartialHomeomorph := Set.mem_singleton_iff.mp h₂
    subst he1; subst he2
    have htrans : e0.toOpenPartialHomeomorph.symm.trans e0.toOpenPartialHomeomorph =
        OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 0)) := by
      exact OpenPartialHomeomorph.ext _ _ (fun _ => Subsingleton.elim _ _)
        (fun _ => Subsingleton.elim _ _) (by simp)
    rw [htrans]
    exact StructureGroupoid.id_mem _
  have : IsManifold (𝓡 0) ∞ Unit := ⟨⟩
  have : LieGroup (𝓡 0) ∞ Unit :=
    { contMDiff_mul := contMDiff_const
      contMDiff_inv := contMDiff_const }
  let csM : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty :=
    { atlas := ∅
      chartAt := fun x => Empty.elim x
      mem_chart_source := fun x => Empty.elim x
      chart_mem_atlas := fun x => Empty.elim x }
  have : HasGroupoid Empty (contDiffGroupoid ∞ (𝓡 0)) := ⟨fun h => False.elim h⟩
  have : IsManifold (𝓡 0) ∞ Empty := ⟨⟩
  have : ContMDiffSMul (𝓡 0) (𝓡 0) ∞ Unit Empty :=
    ⟨fun ⟨_, x⟩ => Empty.elim x⟩
  have : IsEmpty (orbitRel.Quotient Unit Empty) :=
    ⟨fun q => Quotient.inductionOn q (fun x => Empty.elim x)⟩
  let csQ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (orbitRel.Quotient Unit Empty) :=
    { atlas := ∅
      chartAt := fun x => isEmptyElim x
      mem_chart_source := fun x => isEmptyElim x
      chart_mem_atlas := fun x => isEmptyElim x }
  have hcontr := hmain 0 0 1 Unit Empty (fun _ x => Empty.elim x) inferInstance inferInstance csQ
  omega
