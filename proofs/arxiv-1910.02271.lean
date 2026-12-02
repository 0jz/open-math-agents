import OMAStatements.S_arxiv_1910_02271

open OMA.S_arxiv_1910_02271

private lemma R_neg_x : ∀ (n : ℕ) (ν x : ℂ), R n ν (-x) = (-1) ^ n * R n ν x
  | 0, _, _ => by simp [R]
  | 1, ν, x => by simp [R]; ring
  | n + 2, ν, x => by
    simp only [R, R_neg_x (n + 1) ν x, R_neg_x n ν x]
    ring

private lemma R_dual_rec : ∀ (n : ℕ) (ν x : ℂ),
    R (n + 2) ν x = 2 * ν / x * R (n + 1) (ν + 1) x - R n (ν + 2) x
  | 0, ν, x => by
    simp only [R, Nat.cast_zero, zero_add]
    ring
  | 1, ν, x => by
    simp only [R, Nat.cast_one, Nat.cast_zero, zero_add]
    ring
  | n + 2, ν, x => by
    have ih1 := R_dual_rec (n + 1) ν x
    have ih0 := R_dual_rec n ν x
    have hstep : R (n + 4) ν x =
        2 * (ν + ((n + 2 + 1 : ℕ) : ℂ)) / x * R (n + 3) ν x - R (n + 2) ν x := rfl
    rw [hstep, ih1, ih0]
    have h1 : R (n + 3) (ν + 1) x =
        2 * ((ν + 1) + ((n + 1 + 1 : ℕ) : ℂ)) / x * R (n + 2) (ν + 1) x - R (n + 1) (ν + 1) x := rfl
    have h2 : R (n + 2) (ν + 2) x =
        2 * ((ν + 2) + ((n + 1 : ℕ) : ℂ)) / x * R (n + 1) (ν + 2) x - R n (ν + 2) x := rfl
    rw [h1, h2]
    push_cast
    ring

private lemma R_symm_nu : ∀ (n : ℕ) (ν x : ℂ), (-1) ^ n * R n ν x = R n (1 - (n : ℂ) - ν) x
  | 0, ν, x => by simp [R]
  | 1, ν, x => by simp [R]; ring
  | n + 2, ν, x => by
    have ih1 := R_symm_nu (n + 1) ν x
    have ih0 := R_symm_nu n ν x
    rw [R_dual_rec n (1 - ((n + 2 : ℕ) : ℂ) - ν) x]
    have h1 : 1 - ((n + 2 : ℕ) : ℂ) - ν + 1 = 1 - ((n + 1 : ℕ) : ℂ) - ν := by push_cast; ring
    have h2 : 1 - ((n + 2 : ℕ) : ℂ) - ν + 2 = 1 - (n : ℂ) - ν := by push_cast; ring
    rw [h1, h2, ← ih1, ← ih0]
    have hrec : R (n + 2) ν x = 2 * (ν + ((n + 1 : ℕ) : ℂ)) / x * R (n + 1) ν x - R n ν x := rfl
    rw [hrec]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02271.main := by
  intro n
  refine ⟨fun ν x _ => ⟨R_neg_x n ν x, R_symm_nu n ν x⟩, ?_⟩
  intro α _ z
  unfold Q
  have harg : (1 - (n : ℂ) - (n : ℂ) * (-z)) / 2 =
      1 - (n : ℂ) - (1 - (n : ℂ) - (n : ℂ) * z) / 2 := by ring
  rw [harg, ← R_symm_nu n ((1 - (n : ℂ) - (n : ℂ) * z) / 2) (Complex.I * (α : ℂ) * (n : ℂ))]
