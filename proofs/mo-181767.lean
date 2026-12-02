import OMAStatements.S_mo_181767
import Mathlib

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_181767.main := by
  constructor
  · decide +kernel
  · unfold SimpleGraph.IsRegularOfDegree
    decide +kernel
  · decide +kernel
  · unfold Pairwise
    decide +kernel
