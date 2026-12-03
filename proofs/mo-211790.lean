import OMAStatements.S_mo_211790
import Mathlib

private lemma coord_bound {n : ℕ} (x : Fin n → ℝ) (hs : (∑ i, x i ^ 2) = 1) (i : Fin n) : x i ≤ 1 := by
  have h : x i ^ 2 ≤ ∑ j, x j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_211790.main := by
  intro n w m i₀ hm hwi hmin
  constructor
  · intro x hx hs
    calc
      m = m * (∑ i, x i ^ 2) := by rw [hs, mul_one]
      _ = ∑ i, m * x i ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ i, w i * x i := by
        apply Finset.sum_le_sum
        intro i _
        have h : x i ^ 2 ≤ x i := by nlinarith [mul_nonneg (hx i) (sub_nonneg.mpr (coord_bound x hs i))]
        exact (mul_le_mul_of_nonneg_left h hm).trans (mul_le_mul_of_nonneg_right (hmin i) (hx i))
  · refine ⟨fun i => if i = i₀ then 1 else 0, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = i₀ <;> simp [h]
    · simp
    · simp [hwi]
