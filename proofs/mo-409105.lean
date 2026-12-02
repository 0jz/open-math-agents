import OMAStatements.S_mo_409105
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_409105.main := by
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    apply h 0 1
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · simpa using (by linarith [abs_nonneg (a 1)] : |a 0| ≤ 1)
    · simpa using (by linarith [abs_nonneg (a 0)] : |a 1| ≤ 1)
  · intro hy x r hA
    have key : ∀ i : Fin 2, 1 + |x i| ≤ r := by
      intro i
      have h1 : (Pi.single i 1 : Fin 2 → ℝ) ∈ Metric.closedBall x r :=
        hA (by fin_cases i <;> simp)
      have h2 : (Pi.single i (-1) : Fin 2 → ℝ) ∈ Metric.closedBall x r :=
        hA (by fin_cases i <;> simp)
      have h1' := (dist_le_pi_dist _ x i).trans h1
      have h2' := (dist_le_pi_dist _ x i).trans h2
      simp only [Pi.single_eq_same, Real.dist_eq] at h1' h2'
      rw [abs_le] at h1' h2'
      rcases abs_cases (x i) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
    have hr : 0 ≤ r := by linarith [key 0, abs_nonneg (x 0)]
    rw [Metric.mem_closedBall, dist_pi_le_iff hr]
    intro i
    have hyi : |y i| ≤ 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have := (norm_le_pi_norm y i).trans hy
      simpa using this
    have := key i
    rw [Real.dist_eq, abs_le]
    rw [abs_le] at hyi
    rcases abs_cases (x i) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at this <;> constructor <;> linarith
