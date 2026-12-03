import OMAStatements.S_mo_363689
import Mathlib

open WeierstrassCurve WeierstrassCurve.Affine

theorem OMA.solution : type_of% @OMA.S_mo_363689.main := by
  norm_num [OMA.S_mo_363689.W, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈,
    WeierstrassCurve.toAffine, nonsingular_iff, equation_iff, Point.add,
    addY, negY, negAddY, addX]
