import OMAStatements.S_mo_232871
import Mathlib

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_232871.main := by
  intro G _ u hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    apply Prod.ext <;> simp [OMA.S_mo_232871.shear] <;> abel
  · intro x
    simp [OMA.S_mo_232871.shear]
  · intro f h
    have h00 := congrFun h (0, 0)
    have h0u := congrFun h (0, u)
    have hf0 : f 0 = 0 := by
      symm
      simpa [OMA.S_mo_232871.shear] using congrArg Prod.fst h00
    have hneg : f 0 = -u := by
      symm
      simpa [OMA.S_mo_232871.shear] using congrArg Prod.fst h0u
    have hu0 : u = 0 := by
      rw [hf0] at hneg
      simpa using hneg.symm
    apply hu
    simp [hu0]
  · intro f h
    have h00 := congrFun h (0, 0)
    have h0 : f 0 = 0 := by
      symm
      simpa [OMA.S_mo_232871.shear] using congrArg Prod.fst h00
    have hu0 := congrFun h (u, 0)
    have htw : (u + u) = 0 := by
      have hh := congrArg Prod.fst hu0
      simpa [OMA.S_mo_232871.shear, h0] using hh
    exact hu htw
