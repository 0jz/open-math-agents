import OMAStatements.S_mo_295243
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_295243.main := by
  intro n k A hn _ h
  let v : Fin n → ℤ := fun _ => 1
  have hv : A *ᵥ v = (k : ℤ) • v := by
    ext i
    simpa [Matrix.mulVec, dotProduct, v] using h i
  have he := congrArg (fun w => A.adjugate *ᵥ w) hv
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul] at he
  have hi := congrFun he (⟨0, hn⟩ : Fin n)
  have hd : (k : ℤ) ∣ A.det := ⟨_, by simpa [v] using hi⟩
  refine ⟨hd, fun hne => Int.le_of_dvd (abs_pos.mpr hne) ?_⟩
  simp_all
