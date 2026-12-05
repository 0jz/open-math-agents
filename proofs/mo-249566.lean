import OMAStatements.S_mo_249566

open OMA.S_mo_249566 Set

namespace Solve249566

lemma factor (x y F : ℝ) :
    (F - fSol (x, y)) * (F - x * (x - Real.sqrt (x^2 + y^2))) =
      F^2 - x^2 * (2 * F + y^2) := by
  simp only [fSol]
  have hs := Real.sq_sqrt (show 0 ≤ x^2 + y^2 by positivity)
  linear_combination -x^2 * hs

lemma lower_root_nonpos (x y : ℝ) (hx : 0 < x) :
    x * (x - Real.sqrt (x^2 + y^2)) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos hx.le
    (sub_nonpos.mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg y))))

lemma characterize (x y F G : ℝ) (hx : 0 < x) (hF : 0 < F) (hG : 0 < G) :
    (F^2 = x^2 * (2 * F + G) ∧ G^2 = y^2 * G) ↔ (G = y^2 ∧ F = fSol (x,y)) := by
  constructor
  · rintro ⟨h, h'⟩
    have he : G = y^2 := mul_right_cancel₀ hG.ne' (by simpa only [pow_two] using h')
    refine ⟨he, sub_eq_zero.mp ?_⟩
    rw [he] at h
    have hz := (factor x y F).trans (sub_eq_zero.mpr h)
    exact (mul_eq_zero.mp hz).resolve_right
      (sub_pos.mpr ((lower_root_nonpos x y hx).trans_lt hF)).ne'
  · rintro ⟨rfl, rfl⟩
    have he := factor x y (fSol (x,y))
    rw [sub_self, zero_mul] at he
    exact ⟨sub_eq_zero.mp he.symm, by ring⟩

lemma one_le (x y : ℝ) (hx : 0 < x) :
    1 ≤ fSol (x, y) ↔ 1 ≤ x^2 * (2 + y^2) := by
  have hp : 0 < 1 - x * (x - Real.sqrt (x^2 + y^2)) :=
    sub_pos.mpr ((lower_root_nonpos x y hx).trans_lt zero_lt_one)
  have he := factor x y 1
  simp only [one_pow, mul_one] at he
  rw [← sub_nonpos, ← sub_nonpos (b := x^2 * (2 + y^2)), ← he]
  exact ⟨fun h => mul_nonpos_of_nonpos_of_nonneg h hp.le,
    fun h => nonpos_of_mul_nonpos_right (by rwa [mul_comm]) hp⟩

lemma not_quasi : ¬ QuasiconcaveOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) fSol := by
  intro h
  let p : ℝ × ℝ := (2/3, 1/2)
  let q : ℝ × ℝ := (1/2, 10/7)
  have hp : p ∈ {z ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) | 1 ≤ fSol z} := by
    refine ⟨⟨by norm_num [p], by norm_num [p]⟩, ?_⟩
    exact (one_le _ _ (by norm_num : (0 : ℝ) < 2/3)).mpr (by norm_num)
  have hq : q ∈ {z ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) | 1 ≤ fSol z} := by
    refine ⟨⟨by norm_num [q], by norm_num [q]⟩, ?_⟩
    exact (one_le _ _ (by norm_num : (0 : ℝ) < 1/2)).mpr (by norm_num)
  have hm := h 1 hp hq (a := (1/2 : ℝ)) (b := (1/2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have he : (1/2 : ℝ) • p + (1/2 : ℝ) • q = (7/12, 27/28) := by
    ext <;> norm_num [p, q, smul_eq_mul]
  rw [he] at hm
  have hn := (one_le _ _ (by norm_num : (0 : ℝ) < 7/12)).mp hm.2
  norm_num at hn

end Solve249566

theorem OMA.solution : type_of% @OMA.S_mo_249566.main := by
  constructor
  · intro x y F G hx _ hF hG
    exact Solve249566.characterize x y F G hx hF hG
  · exact Solve249566.not_quasi
