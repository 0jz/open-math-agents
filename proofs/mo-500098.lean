import OMAStatements.S_mo_500098
import Mathlib

namespace OMA.W210_500098

def M : Matrix (Fin 2) (Fin 2) ℤ := !![4, 15; -15, -56]
def Mi : Matrix (Fin 2) (Fin 2) ℤ := !![-56, -15; 15, 4]

lemma h1 : M * Mi = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [M, Mi, Matrix.mul_apply, Fin.sum_univ_two]
lemma h2 : Mi * M = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [M, Mi, Matrix.mul_apply, Fin.sum_univ_two]

def A : GL (Fin 2) ℤ := ⟨M, Mi, h1, h2⟩

lemma mapM : (Int.castRingHom (ZMod 15)).mapMatrix M = (4 : ZMod 15) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 15)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [M] <;> decide
lemma mapMi : (Int.castRingHom (ZMod 15)).mapMatrix Mi = (4 : ZMod 15) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 15)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Mi] <;> decide

end OMA.W210_500098

open OMA.W210_500098 in
theorem OMA.solution : type_of% @OMA.S_mo_500098.main := by
  refine ⟨A, ?_, ?_⟩
  · intro X
    have hA : ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = Mi := rfl
    have hA' : ((A : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = M := rfl
    rw [hA, hA']
    change (Int.castRingHom (ZMod 15)).mapMatrix (M * X * Mi) = (Int.castRingHom (ZMod 15)).mapMatrix X
    rw [map_mul, map_mul, mapM, mapMi]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    have : (4 : ZMod 15) * 4 = 1 := by decide
    rw [this, one_smul]
  · intro B hB
    constructor
    · rintro rfl
      have := congrFun (congrFun hB 0) 0
      revert this
      change ((4 : ℤ) : ZMod 15) = 1 → False
      decide
    · rintro rfl
      have := congrFun (congrFun hB 0) 0
      revert this
      change ((-4 : ℤ) : ZMod 15) = 1 → False
      decide

