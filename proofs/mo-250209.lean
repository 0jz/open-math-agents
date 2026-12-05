import OMAStatements.S_mo_250209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250209.main := by
  intro R B S _ _ _ _ _ _ _ _ b t
  intro bS
  haveI : Module.Free S (TensorProduct R S B) := Module.free_of_flat_of_isLocalRing
  rw [LinearMap.eval_charpoly, ← LinearMap.isUnit_iff_isUnit_det]
  have h : algebraMap S (Module.End S (TensorProduct R S B)) t
      - Algebra.lmul S (TensorProduct R S B) bS
      = Algebra.lmul S (TensorProduct R S B) (algebraMap S (TensorProduct R S B) t - bS) := by
    rw [map_sub, AlgHom.commutes]
  rw [h]
  constructor
  · intro hu
    obtain ⟨g, hg⟩ := hu.exists_right_inv
    have h1 : (algebraMap S (TensorProduct R S B) t - bS) * g 1 = 1 := LinearMap.congr_fun hg 1
    exact isUnit_iff_exists_inv.mpr ⟨g 1, h1⟩
  · intro hu
    exact hu.map (Algebra.lmul S (TensorProduct R S B))
