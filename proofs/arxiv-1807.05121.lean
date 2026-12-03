import OMAStatements.S_arxiv_1807_05121

namespace OMA.P_arxiv_1807_05121

open OMA.S_arxiv_1807_05121

private lemma choose_step_upper (m r : ℕ) (hr : r ≤ m) :
    ((m + 1 : ℕ) : ℚ) * (Nat.choose m r : ℚ) =
      ((m + 1 - r : ℕ) : ℚ) * (Nat.choose (m + 1) r : ℚ) := by
  have h1 : (m + 1) * Nat.choose m (m - r) = Nat.choose (m + 1) (m - r + 1) * (m - r + 1) :=
    Nat.add_one_mul_choose_eq m (m - r)
  have h2 : Nat.choose m (m - r) = Nat.choose m r := Nat.choose_symm hr
  have h3 : Nat.choose (m + 1) (m - r + 1) = Nat.choose (m + 1) r := by
    have hsub : m + 1 - r = m - r + 1 := by omega
    rw [← hsub]
    exact Nat.choose_symm (by omega)
  have hnat : (m + 1) * Nat.choose m r = (m + 1 - r) * Nat.choose (m + 1) r := by
    rw [← h2, h1, h3]
    have hsub : m + 1 - r = m - r + 1 := by omega
    rw [hsub, mul_comm]
  exact_mod_cast hnat

theorem solution : ∀ k i : ℕ, 1 ≤ i → i + 3 ≤ k →
    betaSchreyer k i = rankN k i ∧
      coeffA k i = 1 / (6 * (k : ℚ)) * rankN k i * (Nat.choose (k - 4) (i - 1) : ℚ) := by
  intro k i hi hik
  have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk1_ne : (k : ℚ) - 1 ≠ 0 := by
    have : (4 : ℚ) ≤ k := by exact_mod_cast (by omega : 4 ≤ k)
    linarith
  have hi1_ne : (i : ℚ) + 1 ≠ 0 := by positivity
  have hki1_ne : (k : ℚ) - i - 1 ≠ 0 := by
    have : (i : ℚ) + 3 ≤ k := by exact_mod_cast hik
    linarith
  have hrel1 : (k : ℚ) * (Nat.choose (k - 1) i : ℚ) =
      (Nat.choose k (i + 1) : ℚ) * ((i : ℚ) + 1) := by
    have hnat : k * Nat.choose (k - 1) i = Nat.choose k (i + 1) * (i + 1) := by
      have := Nat.add_one_mul_choose_eq (k - 1) i
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
    exact_mod_cast hnat
  have hrel2 : ((k : ℚ) - 1) * (Nat.choose (k - 2) (i - 1) : ℚ) =
      (Nat.choose (k - 1) i : ℚ) * (i : ℚ) := by
    have hnat : (k - 1) * Nat.choose (k - 2) (i - 1) = Nat.choose (k - 1) i * i := by
      have := Nat.add_one_mul_choose_eq (k - 2) (i - 1)
      rwa [show k - 2 + 1 = k - 1 by omega, show i - 1 + 1 = i by omega] at this
    have hq : ((k - 1 : ℕ) : ℚ) * (Nat.choose (k - 2) (i - 1) : ℚ) =
        (Nat.choose (k - 1) i : ℚ) * (i : ℚ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hq
  have hbeta : betaSchreyer k i = rankN k i := by
    unfold betaSchreyer rankN
    have hcomb : (i : ℚ) * ((i : ℚ) + 1) * (Nat.choose k (i + 1) : ℚ) =
        (k : ℚ) * ((k : ℚ) - 1) * (Nat.choose (k - 2) (i - 1) : ℚ) := by
      calc
        (i : ℚ) * ((i : ℚ) + 1) * (Nat.choose k (i + 1) : ℚ)
            = (i : ℚ) * ((Nat.choose k (i + 1) : ℚ) * ((i : ℚ) + 1)) := by ring
        _ = (i : ℚ) * ((k : ℚ) * (Nat.choose (k - 1) i : ℚ)) := by rw [← hrel1]
        _ = (k : ℚ) * ((Nat.choose (k - 1) i : ℚ) * (i : ℚ)) := by ring
        _ = (k : ℚ) * (((k : ℚ) - 1) * (Nat.choose (k - 2) (i - 1) : ℚ)) := by rw [← hrel2]
        _ = (k : ℚ) * ((k : ℚ) - 1) * (Nat.choose (k - 2) (i - 1) : ℚ) := by ring
    field_simp [hk1_ne, hi1_ne]
    linear_combination ((k : ℚ) - 2 - (i : ℚ)) * hcomb
  refine ⟨hbeta, ?_⟩
  have hstep1 : ((k : ℚ) - 3) * (Nat.choose (k - 4) (i - 1) : ℚ) =
      ((k : ℚ) - 2 - i) * (Nat.choose (k - 3) (i - 1) : ℚ) := by
    have h := choose_step_upper (k - 4) (i - 1) (by omega)
    rw [show k - 4 + 1 = k - 3 by omega, show k - 3 - (i - 1) = k - 2 - i by omega] at h
    rw [Nat.cast_sub (by omega : 3 ≤ k), Nat.cast_sub (by omega : i ≤ k - 2),
      Nat.cast_sub (by omega : 2 ≤ k)] at h
    push_cast at h
    exact h
  have hstep2 : ((k : ℚ) - 2) * (Nat.choose (k - 3) (i - 1) : ℚ) =
      ((k : ℚ) - i - 1) * (Nat.choose (k - 2) (i - 1) : ℚ) := by
    have h := choose_step_upper (k - 3) (i - 1) (by omega)
    rw [show k - 3 + 1 = k - 2 by omega, show k - 2 - (i - 1) = k - 1 - i by omega] at h
    rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : i ≤ k - 1),
      Nat.cast_sub (by omega : 1 ≤ k)] at h
    push_cast at h
    linarith
  have hcomb2 : ((k : ℚ) - 2) * ((k : ℚ) - 3) * (Nat.choose (k - 4) (i - 1) : ℚ) =
      ((k : ℚ) - i - 1) * ((k : ℚ) - 2 - i) * (Nat.choose (k - 2) (i - 1) : ℚ) := by
    calc
      ((k : ℚ) - 2) * ((k : ℚ) - 3) * (Nat.choose (k - 4) (i - 1) : ℚ)
          = ((k : ℚ) - 2) * (((k : ℚ) - 3) * (Nat.choose (k - 4) (i - 1) : ℚ)) := by ring
      _ = ((k : ℚ) - 2) * (((k : ℚ) - 2 - i) * (Nat.choose (k - 3) (i - 1) : ℚ)) := by rw [hstep1]
      _ = ((k : ℚ) - 2 - i) * (((k : ℚ) - 2) * (Nat.choose (k - 3) (i - 1) : ℚ)) := by ring
      _ = ((k : ℚ) - 2 - i) * (((k : ℚ) - i - 1) * (Nat.choose (k - 2) (i - 1) : ℚ)) := by
            rw [hstep2]
      _ = ((k : ℚ) - i - 1) * ((k : ℚ) - 2 - i) * (Nat.choose (k - 2) (i - 1) : ℚ) := by ring
  unfold coeffA rankN
  field_simp [hk_ne, hi1_ne, hki1_ne]
  linear_combination (Nat.choose (k - 4) (i - 1) : ℚ) * hcomb2

end OMA.P_arxiv_1807_05121

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_05121.main := OMA.P_arxiv_1807_05121.solution
