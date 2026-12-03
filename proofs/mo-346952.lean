import OMAStatements.S_mo_346952
import Mathlib

open scoped Manifold ContDiff

 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346952.main) := by
  intro h
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) := ⊥
  obtain ⟨L, Γ, H, _, _, ⟨e⟩⟩ := h 1 U
  letI := L.group
  letI := L.topologicalSpace
  exact (e.symm (Quotient.mk _ (1 : L.carrier))).property
