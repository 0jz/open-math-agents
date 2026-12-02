import OMAStatements.S_mo_431581
import Mathlib

open Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431581.main) := by
  intro h
  obtain ⟨R, θ, hRR, hdet, hne, -, hobj⟩ := h ![![4,3,0],![3,4,0],![1,0,0]] ![![1,0,0],![0,1,0],![0,0,1]]
    (by intro k; fin_cases k <;> simp [dotProduct, Fin.sum_univ_three])
  apply hne
  have hRRt : R * R.transpose = 1 := mul_eq_one_comm.mp hRR
  unfold OMA.S_mo_431581.objective at hobj
  have key : ∀ k, R.mulVec (OMA.S_mo_431581.axisRotate ((![![1,0,0],![0,1,0],![0,0,1]] : Fin 3 → Fin 3 → ℝ) k) (θ k) ((![![4,3,0],![3,4,0],![1,0,0]] : Fin 3 → Fin 3 → ℝ) k)) = (![![4,3,0],![3,4,0],![1,0,0]] : Fin 3 → Fin 3 → ℝ) k := by
    intro k
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg (fun i _ => sq_nonneg _))).1 hobj k (Finset.mem_univ _)
    funext i
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1 h1 i (Finset.mem_univ _)
    have h3 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
    linarith
  have key2 : ∀ k, OMA.S_mo_431581.axisRotate ((![![1,0,0],![0,1,0],![0,0,1]] : Fin 3 → Fin 3 → ℝ) k) (θ k) ((![![4,3,0],![3,4,0],![1,0,0]] : Fin 3 → Fin 3 → ℝ) k) = R.transpose.mulVec ((![![4,3,0],![3,4,0],![1,0,0]] : Fin 3 → Fin 3 → ℝ) k) := by
    intro k
    have := congrArg (R.transpose.mulVec) (key k)
    rw [Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec] at this
    exact this
  have a00 := congrFun (key2 0) 0
  have a01 := congrFun (key2 0) 1
  have a02 := congrFun (key2 0) 2
  have a10 := congrFun (key2 1) 0
  have a11 := congrFun (key2 1) 1
  have a12 := congrFun (key2 1) 2
  simp [OMA.S_mo_431581.axisRotate, Matrix.mulVec, dotProduct, Fin.sum_univ_three, crossProduct] at a00 a01 a02 a10 a11 a12
  have r00 := congrFun (congrFun hRRt 0) 0
  have r01 := congrFun (congrFun hRRt 0) 1
  have r11 := congrFun (congrFun hRRt 1) 1
  have r20 := congrFun (congrFun hRRt 2) 0
  have r21 := congrFun (congrFun hRRt 2) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three] at r00 r01 r11 r20 r21
  rw [Matrix.det_fin_three] at hdet
  clear hobj key key2 h hRR hRRt
  have hc0 := Real.cos_le_one (θ 0)
  have hc1 := Real.cos_le_one (θ 1)
  have hcs0 := Real.sin_sq_add_cos_sq (θ 0)
  have hcs1 := Real.sin_sq_add_cos_sq (θ 1)
  have hn0 := Real.neg_one_le_cos (θ 0)
  have hn1 := Real.neg_one_le_cos (θ 1)
  generalize Real.cos (θ 0) = c0 at *
  generalize Real.cos (θ 1) = c1 at *
  generalize Real.sin (θ 0) = s0 at *
  generalize Real.sin (θ 1) = s1 at *
  have e1 : (4:ℝ) = R 0 0 * 4 + R 1 0 * 3 := by linarith
  have e2 : (4:ℝ) = R 0 1 * 3 + R 1 1 * 4 := by linarith
  have p1 : 12 * c1 = (R 0 0 * 4 + R 1 0 * 3) * (R 0 0 * 3 + R 1 0 * 4) := by
    rw [← e1, ← a10]; ring
  have p2 : 12 * c0 = (R 0 1 * 4 + R 1 1 * 3) * (R 0 1 * 3 + R 1 1 * 4) := by
    rw [← e2, ← a01]; ring
  have p3 : -(9 * s0 * s1) = (R 0 2 * 4 + R 1 2 * 3) * (R 0 2 * 3 + R 1 2 * 4) := by
    rw [← a02, ← a12]; ring
  have hip : 12 * c1 + 12 * c0 - 9 * s0 * s1 = 24 := by
    linear_combination p1 + p2 + p3 + 12 * r00 + 12 * r11 + 25 * r01
  have q0 : s0 ^ 2 ≤ 2 * (1 - c0) := by nlinarith
  have q1 : s1 ^ 2 ≤ 2 * (1 - c1) := by nlinarith
  have hs : s0 ^ 2 + s1 ^ 2 ≤ 0 := by nlinarith [sq_nonneg (s0 + s1)]
  have hs0 : s0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [sq_nonneg s1]) (sq_nonneg s0))
  have hs1 : s1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [sq_nonneg s0]) (sq_nonneg s1))
  subst hs0 hs1
  have hc0' : c0 = 1 := by linarith
  have hc1' : c1 = 1 := by linarith
  subst hc0' hc1'
  have R00 : R 0 0 = 1 := by linarith
  have R10 : R 1 0 = 0 := by linarith
  have R01 : R 0 1 = 0 := by linarith
  have R11 : R 1 1 = 1 := by linarith
  have R02 : R 0 2 = 0 := by linarith
  have R12 : R 1 2 = 0 := by linarith
  rw [R00, R01, R02] at r20
  rw [R10, R11, R12] at r21
  have R20 : R 2 0 = 0 := by linarith
  have R21 : R 2 1 = 0 := by linarith
  rw [R00, R01, R02, R10, R11, R12, R20, R21] at hdet
  have R22 : R 2 2 = 1 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R00, R01, R02, R10, R11, R12, R20, R21, R22]
