import OMAStatements.S_mo_234749
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_234749.main := by
  intro A B C D hAB hCD
  let X : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (1-t) • A + t • C
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (1-t) • B + t • D
  have hid : ∀ t : ℝ, X t * Y t - Y t * X t =
      (t * (1-t)) • (A * D + C * B - (B * C + D * A)) := by
    intro t
    dsimp [X, Y]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, hAB, hCD, mul_comm (1 - t) t]
    abel
  constructor
  · intro h
    have hz := h (1/2 : ℝ)
    have hz' : X (1/2) * Y (1/2) - Y (1/2) * X (1/2) = 0 := by
      rw [sub_eq_zero]
      exact hz
    rw [hid] at hz'
    have hs : ((1/2 : ℝ) * (1 - 1/2)) ≠ 0 := by norm_num
    have hm : A * D + C * B - (B * C + D * A) = 0 := by
      exact (smul_eq_zero.mp hz').resolve_left hs
    exact sub_eq_zero.mp hm
  · intro h t
    have hz : X t * Y t - Y t * X t = 0 := by
      rw [hid, h]
      simp
    exact sub_eq_zero.mp hz
