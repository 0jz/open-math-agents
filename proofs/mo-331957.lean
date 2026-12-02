import OMAStatements.S_mo_331957
import Mathlib

theorem OMA.W228.mid_eq (x : ℝ × ℝ) (p q r : ℝ) (hr : 0 ≤ r)
    (h : 1 - OMA.S_mo_331957.dot x x = r ^ 2) :
    OMA.S_mo_331957.midpoint x p q =
      (p * (1 / r) * x.1 / (p * (1 / r) + q), p * (1 / r) * x.2 / (p * (1 / r) + q)) := by
  unfold OMA.S_mo_331957.midpoint
  rw [h, Real.sqrt_sq hr]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331957.main) := by
  intro h
  have h1 := h (3 / 5, 0) (48 / 65, 36 / 65) (1 / 10) 1
    (by norm_num [OMA.S_mo_331957.dot]) (by norm_num [OMA.S_mo_331957.dot])
    (by norm_num [OMA.S_mo_331957.cross]) (by norm_num) (by norm_num)
  have hx : OMA.S_mo_331957.midpoint (3 / 5, 0) (1 / 10) 1 = (1 / 15, 0) := by
    rw [OMA.W228.mid_eq (3 / 5, 0) (1 / 10) 1 (4 / 5) (by norm_num)
      (by norm_num [OMA.S_mo_331957.dot])]
    norm_num
  have hy : OMA.S_mo_331957.midpoint (48 / 65, 36 / 65) (1 / 10) 1 = (16 / 105, 4 / 35) := by
    rw [OMA.W228.mid_eq (48 / 65, 36 / 65) (1 / 10) 1 (5 / 13) (by norm_num)
      (by norm_num [OMA.S_mo_331957.dot])]
    norm_num
  rw [hx, hy] at h1
  norm_num [OMA.S_mo_331957.sinSq, OMA.S_mo_331957.dot, OMA.S_mo_331957.sub,
    OMA.S_mo_331957.cross] at h1
