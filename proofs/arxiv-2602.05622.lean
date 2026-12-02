import OMAStatements.S_arxiv_2602_05622
import Mathlib

private lemma geo (x : ℝ) (hx : 0 < x) (hx1 : x < 1) : HasSum (fun n : ℕ => x^(n+1)) (x/(1-x)) := by
  simpa [pow_succ, div_eq_mul_inv, mul_comm] using (hasSum_geometric_of_lt_one hx.le hx1).mul_left x

private lemma hs (x : ℝ) (hx : 0 < x) (hx1 : x < 1) : HasSum (fun n : ℕ => x^(n+1)*(1-x)*(harmonic (n+1) : ℝ)) (-Real.log (1-x)) := by
  have A := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rwa [abs_of_pos hx])
  have B := hasSum_geometric_of_lt_one hx.le hx1
  have C := hasSum_sum_range_mul_of_summable_norm A.summable.norm B.summable.norm
  have D := C.mul_right (1-x)
  simp only [A.tsum_eq, B.tsum_eq] at D
  convert D using 1 <;> try rfl
  · funext n
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have h : k+1+(n-k) = n+1 := by have := Finset.mem_range.mp hk; omega
    rw [← h, pow_add]
    push_cast
    ring
  · field_simp [ne_of_gt (sub_pos.mpr hx1)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_05622.main := by
  intro p α τ hp hp1 hl hu ha ht
  have hq : 0 < 1-p := by linarith
  have hq1 : 1-p < 1 := by linarith
  have E := hs (1-p) hq hq1
  have G := geo (1-p) hq hq1
  rw [sub_sub_cancel] at E G
  refine ⟨?_, (geo p hp hp1).add G, ?_⟩
  · convert ((hs p hp hp1).sub E).mul_left τ using 1 <;> try rfl
    · funext n; ring
    · rw [Real.log_div hp.ne' hq.ne']; ring
  · have A := div_le_div_of_nonneg_left hp.le (show 0 < 1-α by linarith) (show 1-α ≤ 1-p by linarith)
    have B := div_le_div_of_nonneg_left hq.le (show 0 < 1-α by linarith) hl
    linarith [show p/(1-α)+(1-p)/(1-α) = 1/(1-α) by ring]
