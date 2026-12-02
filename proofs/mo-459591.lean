import OMAStatements.S_mo_459591
import Mathlib

open scoped Distributions

 theorem OMA.solution : type_of% @OMA.S_mo_459591.main := by
  intro d t hgroup hsmul hlc hdual
  letI : TopologicalSpace (OMA.S_mo_459591.TestSpace d) := inferInstance
  letI : IsTopologicalAddGroup (OMA.S_mo_459591.TestSpace d) := inferInstance
  letI : ContinuousSMul ℂ (OMA.S_mo_459591.TestSpace d) := inferInstance
  letI : LocallyConvexSpace ℝ (OMA.S_mo_459591.TestSpace d) := inferInstance
  trivial
