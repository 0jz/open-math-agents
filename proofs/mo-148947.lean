import OMAStatements.S_mo_148947

namespace OMA.S_mo_148947_Proof

theorem key (m : ℕ) (g h : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin m)) (B c : ℝ)
    (hB : 0 ≤ B) (hc : 0 < c) (hg : ∀ y, |g y| ≤ B)
    (H : ∀ w y, w * g (x w) + h (x w) + c * dist (x w) y ^ 2 ≤ w * g y + h y) :
    Continuous x := by
  rw [Metric.continuous_iff]
  intro w ε hε
  refine ⟨c * ε ^ 2 / (2 * B + 1), by positivity, ?_⟩
  intro w' hw'
  rw [Real.dist_eq] at hw'
  have h1 := H w (x w')
  have h2 := H w' (x w)
  rw [dist_comm] at h1
  have hd : 0 ≤ dist (x w') (x w) := dist_nonneg
  have key : 2 * c * dist (x w') (x w) ^ 2 ≤ (w - w') * (g (x w') - g (x w)) := by
    nlinarith
  have hb1 := hg (x w')
  have hb2 := hg (x w)
  have hgd : |g (x w') - g (x w)| ≤ 2 * B := by
    calc |g (x w') - g (x w)| ≤ |g (x w')| + |g (x w)| := abs_sub _ _
      _ ≤ 2 * B := by linarith
  have hprod : (w - w') * (g (x w') - g (x w)) ≤ |w' - w| * (2 * B) := by
    calc (w - w') * (g (x w') - g (x w)) ≤ |(w - w') * (g (x w') - g (x w))| := le_abs_self _
      _ = |w' - w| * |g (x w') - g (x w)| := by rw [abs_mul, abs_sub_comm]
      _ ≤ |w' - w| * (2 * B) := by
        apply mul_le_mul_of_nonneg_left hgd (abs_nonneg _)
  have hlt : |w' - w| * (2 * B) < c * ε ^ 2 := by
    have h3 : |w' - w| * (2 * B + 1) < c * ε ^ 2 := by
      rw [lt_div_iff₀ (by positivity)] at hw'
      exact hw'
    nlinarith [abs_nonneg (w' - w)]
  have hsq : dist (x w') (x w) ^ 2 < ε ^ 2 := by
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

end OMA.S_mo_148947_Proof

theorem OMA.solution : type_of% @OMA.S_mo_148947.main := by
  intro m g h x B c hB hc hg H
  exact OMA.S_mo_148947_Proof.key m g h x B c hB hc hg H
