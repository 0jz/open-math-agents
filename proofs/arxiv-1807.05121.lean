import OMAStatements.S_arxiv_1807_05121
import Mathlib

open OMA.S_arxiv_1807_05121

private lemma col (n j : ℕ) (h : j ≤ n+1) :
    (n.choose j : ℚ) * (n+1) = ((n+1).choose j : ℚ) * ((n:ℚ)+1-j) := by
  have e := Nat.choose_mul_succ_eq n j
  have f : (n.choose j : ℚ) * ((n+1:ℕ):ℚ) = ((n+1).choose j : ℚ) * ((n+1-j:ℕ):ℚ) := by exact_mod_cast e
  simpa [Nat.cast_sub h] using f

private lemma diag (n j : ℕ) (h : j ≤ n) :
    (((n+1).choose (j+1) : ℕ) : ℚ) * (j+1) = (n.choose j : ℚ) * (n+1) := by
  have e := Nat.choose_succ_right_eq n j
  have f : (n.choose (j+1) : ℚ) * (j+1) = (n.choose j : ℚ) * ((n:ℚ)-j) := by
    simpa [Nat.cast_sub h] using (show (n.choose (j+1) : ℚ) * ((j+1:ℕ):ℚ) = (n.choose j : ℚ) * ((n-j:ℕ):ℚ) by exact_mod_cast e)
  rw [Nat.choose_succ_succ, Nat.cast_add]
  linarith only [f]

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_05121.main := by
  intro k i hi hik
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  obtain ⟨n,rfl⟩ : ∃ n, k = n+4 := ⟨k-4, by omega⟩
  have a := diag (n+3) (j+1) (by omega)
  have b := diag (n+2) j (by omega)
  have c := col n j (by omega)
  have d := col (n+1) j (by omega)
  unfold betaSchreyer rankN coeffA
  simp only [Nat.add_sub_cancel, Nat.reduceSubDiff, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at *
  have hj : (j:ℚ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
  constructor
  · rw [(eq_div_iff (by positivity)).2 a, (eq_div_iff (by positivity)).2 b]
    field_simp (disch := first | positivity | linarith [Nat.cast_nonneg (α := ℚ) n])
    <;> ring
  · rw [(eq_div_iff (by linarith : (n:ℚ)+1+1-j ≠ 0)).2 d.symm, (eq_div_iff (by linarith : (n:ℚ)+1-j ≠ 0)).2 c.symm]
    field_simp (disch := first | positivity | linarith [Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) j])
    <;> ring
