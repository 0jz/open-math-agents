import OMAStatements.S_mo_221918

namespace OMA.S_mo_221918

open Matrix

private lemma w_main : ∀ (k : ℕ) (C : ℝ), 1 ≤ k → Valid k C →
    (((2*k : ℕ) : ℝ) - 1) ^ (2*k) ≤ 2 ^ (2*k) * C := by
  intro k C hk hvalid
  let n : ℕ := 2 * k
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1
  have hspec := hvalid n A
  have htrA : A.trace = (n : ℝ) := by
    simp [Matrix.trace, Matrix.diag, A]
  have hAAt : A * A.transpose = (n : ℝ) • A := by
    ext i j
    simp [Matrix.mul_apply, Matrix.transpose_apply, A]
  have htrAAt : (A * A.transpose).trace = (n : ℝ) ^ 2 := by
    rw [hAAt, Matrix.trace_smul, htrA, smul_eq_mul, sq]
  have hAAt_pow : ∀ m : ℕ, 1 ≤ m → (A * A.transpose) ^ m = ((n : ℝ) ^ (2 * m - 1)) • A := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simpa using hAAt
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        rw [pow_succ, ih hm1, hAAt, smul_mul_smul_comm]
        have hAA : A * A = (n : ℝ) • A := by
          ext i j; simp [Matrix.mul_apply, A]
        rw [hAA, smul_smul]
        congr 1
        have hexp : 2 * m - 1 + 1 + 1 = 2 * (m + 1) - 1 := by omega
        rw [← hexp, pow_succ, pow_succ]
  have htrPow : ((A * A.transpose) ^ k).trace = (n : ℝ) ^ (2 * k) := by
    rw [hAAt_pow k hk, Matrix.trace_smul, htrA, smul_eq_mul, ← pow_succ]
    congr 1; omega
  have hrhs : 2 ^ n * C * ((A * A.transpose).trace ^ k + ((A * A.transpose) ^ k).trace) =
      2 * (n : ℝ) ^ (2 * k) * (2 ^ (2 * k) * C) := by
    rw [htrAAt, htrPow, ← pow_mul]
    dsimp only [n]
    ring
  have hquad_all : ∀ b : Bool, quad A (fun _ => b) = (n : ℝ) ^ 2 := fun b => by
    dsimp only [quad, A]
    cases b <;> simp [sign, sq]
  have hne : (fun _ : Fin n => true) ≠ (fun _ : Fin n => false) := by
    intro h
    have h0 := congrFun h ⟨0, by dsimp only [n]; omega⟩
    simp at h0
  have hlhs_ge : 2 * ((n : ℝ) * ((n : ℝ) - 1)) ^ (2 * k) ≤
      ∑ s : Fin n → Bool, |quad A s - A.trace| ^ (2 * k) := by
    have hsub : ({(fun _ : Fin n => true), (fun _ : Fin n => false)} : Finset (Fin n → Bool)) ⊆
        Finset.univ := Finset.subset_univ _
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun s : Fin n → Bool => |quad A s - A.trace| ^ (2 * k)) hsub
      (fun s _ _ => pow_nonneg (abs_nonneg _) (2 * k))
    rw [Finset.sum_pair hne] at hsum_le
    have hval : ∀ b : Bool, |quad A (fun _ => b) - A.trace| ^ (2 * k) =
        ((n : ℝ) * ((n : ℝ) - 1)) ^ (2 * k) := fun b => by
      rw [hquad_all b, htrA]
      have hfac : (n : ℝ) ^ 2 - (n : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by ring
      have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by dsimp only [n]; omega)
        nlinarith
      rw [hfac, abs_of_nonneg hnn]
    rw [hval true, hval false] at hsum_le
    linarith
  have hcomb : 2 * (n : ℝ) ^ (2 * k) * ((n : ℝ) - 1) ^ (2 * k) ≤
      2 * (n : ℝ) ^ (2 * k) * (2 ^ (2 * k) * C) := by
    rw [← hrhs]
    have : 2 * (n : ℝ) ^ (2 * k) * ((n : ℝ) - 1) ^ (2 * k) =
        2 * ((n : ℝ) * ((n : ℝ) - 1)) ^ (2 * k) := by rw [mul_pow]; ring
    rw [this]
    exact le_trans hlhs_ge hspec
  have hpos : 0 < 2 * (n : ℝ) ^ (2 * k) := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by dsimp only [n]; omega)
    positivity
  exact le_of_mul_le_mul_left hcomb hpos

end OMA.S_mo_221918

theorem OMA.solution : type_of% @OMA.S_mo_221918.main := OMA.S_mo_221918.w_main
