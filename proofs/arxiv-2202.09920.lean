import OMAStatements.S_arxiv_2202_09920
import Mathlib

namespace OMA.W295Quad

theorem dist2 (P Q : EuclideanSpace ℝ (Fin 2)) :
    dist P Q = Real.sqrt ((P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem dist2_sq (P Q : EuclideanSpace ℝ (Fin 2)) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [dist2, Real.sq_sqrt (by positivity)]

theorem shoelace (A B C D : EuclideanSpace ℝ (Fin 2)) :
    (A 0 * B 1 - B 0 * A 1) + (B 0 * C 1 - C 0 * B 1) + (C 0 * D 1 - D 0 * C 1)
      + (D 0 * A 1 - A 0 * D 1) = (C 0 - A 0) * (D 1 - B 1) - (C 1 - A 1) * (D 0 - B 0) := by
  ring

theorem key (A B C D : EuclideanSpace ℝ (Fin 2)) :
    ((C 0 - A 0) * (D 1 - B 1) - (C 1 - A 1) * (D 0 - B 0)) ^ 2
      + ((C 0 - A 0) * (D 0 - B 0) + (C 1 - A 1) * (D 1 - B 1)) ^ 2
      = dist A C ^ 2 * dist B D ^ 2 := by
  rw [dist2_sq, dist2_sq]
  ring

theorem bound (A B C D : EuclideanSpace ℝ (Fin 2)) :
    |(C 0 - A 0) * (D 1 - B 1) - (C 1 - A 1) * (D 0 - B 0)| ≤ dist A C * dist B D := by
  have h := key A B C D
  have h1 : 0 ≤ dist A C * dist B D := by positivity
  apply abs_le_of_sq_le_sq _ h1
  nlinarith [sq_nonneg ((C 0 - A 0) * (D 0 - B 0) + (C 1 - A 1) * (D 1 - B 1))]

end OMA.W295Quad

open OMA.W295Quad in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_09920.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d A B C D hD
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hD
    unfold OMA.S_arxiv_2202_09920.quadArea
    rw [shoelace]
    have hb := bound A B C D
    have : dist A C * dist B D ≤ d * d :=
      mul_le_mul h2 h5 dist_nonneg (le_trans dist_nonneg h2)
    nlinarith
  · intro d hd
    refine ⟨WithLp.toLp 2 ![d / 2, 0], WithLp.toLp 2 ![0, d / 2],
      WithLp.toLp 2 ![-(d / 2), 0], WithLp.toLp 2 ![0, -(d / 2)], ?_⟩
    simp only [OMA.S_arxiv_2202_09920.LeftTurn, OMA.S_arxiv_2202_09920.DiamLe,
      OMA.S_arxiv_2202_09920.quadArea, dist2, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
    have hs : ∀ x : ℝ, x ≤ d ^ 2 → Real.sqrt x ≤ d := fun x hx =>
      (Real.sqrt_le_sqrt hx).trans (Real.sqrt_sq hd.le).le
    have hd2 := sq_pos_of_pos hd
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
      ⟨hs _ (by nlinarith), hs _ (by nlinarith), hs _ (by nlinarith), hs _ (by nlinarith),
        hs _ (by nlinarith), hs _ (by nlinarith)⟩, ?_, ?_⟩
    · rw [show (d / 2 - -(d / 2)) ^ 2 + (0 - 0 : ℝ) ^ 2 = d ^ 2 by ring, Real.sqrt_sq hd.le]
    · rw [abs_of_pos (by nlinarith)]
      ring
  · intro d A B C D hD hA
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hD
    unfold OMA.S_arxiv_2202_09920.quadArea at hA
    rw [shoelace] at hA
    have hb := bound A B C D
    have hk := key A B C D
    have ha0 := dist_nonneg (x := A) (y := C)
    have hb0 := dist_nonneg (x := B) (y := D)
    have hab : dist A C * dist B D ≤ d * d :=
      mul_le_mul h2 h5 hb0 (le_trans ha0 h2)
    have heq : dist A C * dist B D = d * d := by
      have : |(C 0 - A 0) * (D 1 - B 1) - (C 1 - A 1) * (D 0 - B 0)| = d ^ 2 := by linarith
      nlinarith
    have hAC : dist A C = d := by
      rcases eq_or_lt_of_le (le_trans ha0 h2) with h0 | hpos
      · rw [← h0] at h2 ⊢; linarith
      · by_contra hne
        have hlt : dist A C < d := lt_of_le_of_ne h2 hne
        have : dist A C * dist B D < d * d := by
          calc dist A C * dist B D ≤ dist A C * d := mul_le_mul_of_nonneg_left h5 ha0
            _ < d * d := mul_lt_mul_of_pos_right hlt hpos
        linarith
    have hBD : dist B D = d := by
      rcases eq_or_lt_of_le (le_trans ha0 h2) with h0 | hpos
      · rw [← h0] at h5 ⊢; linarith
      · by_contra hne
        have hlt : dist B D < d := lt_of_le_of_ne h5 hne
        have : dist A C * dist B D < d * d := by
          calc dist A C * dist B D ≤ d * dist B D := mul_le_mul_of_nonneg_right h2 hb0
            _ < d * d := mul_lt_mul_of_pos_left hlt hpos
        linarith
    refine ⟨hAC, hBD, ?_⟩
    have hX : ((C 0 - A 0) * (D 1 - B 1) - (C 1 - A 1) * (D 0 - B 0)) ^ 2 = (d ^ 2) ^ 2 := by
      have : |(C 0 - A 0) * (D 1 - B 1) - (C 1 - A 1) * (D 0 - B 0)| = d ^ 2 := by linarith
      rw [← this, sq_abs]
    rw [hAC, hBD, hX] at hk
    have hdot : (C 0 - A 0) * (D 0 - B 0) + (C 1 - A 1) * (D 1 - B 1) = 0 := by
      have : ((C 0 - A 0) * (D 0 - B 0) + (C 1 - A 1) * (D 1 - B 1)) ^ 2 = 0 := by nlinarith
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      PiLp.sub_apply, star_trivial]
    linarith [hdot]
