import OMAStatements.S_arxiv_2409_02801
import Mathlib
open OMA.S_arxiv_2409_02801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_02801.main) := by
  intro h
  let w : List Nat := [1,0,0,0,0,1,1,0,0,0,1,0,1,0,0,0,0,0,1,0]
  have hw : w.all (· ≤ 1) = true := by decide
  have a := (h 1 (by decide) [1] (by decide) (by decide) (by simp)).1 w (by simpa [validWord] using hw)
  unfold w at a
  cbv at a
  cases a
