import OMAStatements.S_mo_456216
import Mathlib

open OMA.S_mo_456216 in
theorem OMA.solution : type_of% @OMA.S_mo_456216.main := by
  intro X _ f g h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_456216.iterateDist]
  · simp only [OMA.S_mo_456216.iterateDist]
    congr 1; funext x; congr 1; funext n; exact edist_comm _ _
  · simp only [OMA.S_mo_456216.iterateDist]
    refine iSup_le fun x => iSup_le fun n => ?_
    calc edist ((f^[n]) x) ((h^[n]) x)
        ≤ edist ((f^[n]) x) ((g^[n]) x) + edist ((g^[n]) x) ((h^[n]) x) := edist_triangle _ _ _
      _ ≤ _ := add_le_add (le_iSup_of_le x (le_iSup (fun n => edist ((f^[n]) x) ((g^[n]) x)) n))
              (le_iSup_of_le x (le_iSup (fun n => edist ((g^[n]) x) ((h^[n]) x)) n))
  · constructor
    · intro h0
      funext x
      have : edist ((f^[1]) x) ((g^[1]) x) = 0 := by
        rw [← nonpos_iff_eq_zero, ← h0]
        exact le_iSup_of_le x (le_iSup (fun n => edist ((f^[n]) x) ((g^[n]) x)) 1)
      simpa using this
    · rintro rfl; simp [OMA.S_mo_456216.iterateDist]
