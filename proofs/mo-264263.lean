import OMAStatements.S_mo_264263
import Mathlib
open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_264263.main := by
  intro Z H p _ _ _
  have hc := p.isClosedMap _ p.isOpen_smoothLocus.isClosed_compl
  convert hc.isOpen_compl using 1
  ext h
  simp [Set.mem_image, Set.mem_compl_iff]
  grind
