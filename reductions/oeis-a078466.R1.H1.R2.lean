import OMAReductions.R_oeis_a078466_R1

/-!
# A078466: descent for two infinite families of seeds

An odd seed congruent to 3 modulo 8 has a tail common to the strictly
smaller odd seed (n+1)/4. For q = 2^k, the even seed 8q-2 reaches the
pair (1, 5q-3) after 3k+6 steps. Both families therefore follow from
strong induction on the seed.
-/

-- Credit: @Goldgom

namespace OMA.R_oeis_a078466_R1_H1_R2

open OMA.S_oeis_a078466

/-- Two equal consecutive values determine equal tails of the recurrences. -/
theorem tails_eq {n m k l : ℕ}
    (h0 : x n (k + 1) = x m (l + 1))
    (h1 : x n (k + 2) = x m (l + 2)) (j : ℕ) :
    x n (k + j + 1) = x m (l + j + 1) := by
  induction j using Nat.twoStepInduction with
  | zero => exact h0
  | one =>
    simpa only [Nat.add_assoc] using h1
  | more j ih0 ih1 =>
    have hn : x n (k + (j + 2) + 1) =
        step (x n (k + j + 1)) (x n (k + (j + 1) + 1)) := by
      rw [show k + (j + 2) + 1 = (k + j) + 3 by omega,
        show k + (j + 1) + 1 = (k + j) + 2 by omega, x]
    have hm : x m (l + (j + 2) + 1) =
        step (x m (l + j + 1)) (x m (l + (j + 1) + 1)) := by
      rw [show l + (j + 2) + 1 = (l + j) + 3 by omega,
        show l + (j + 1) + 1 = (l + j) + 2 by omega, x]
    exact hn.trans ((congrArg₂ step ih0 ih1).trans hm.symm)

/-- Starting with (4m-1), for positive odd (m), gives the tail of
the orbit starting with (m), shifted by two terms. -/
theorem odd_merge (m : ℕ) (hm : 1 ≤ m) (ho : Odd m) (j : ℕ) :
    x (4 * m - 1) (4 + j) = x m (2 + j) := by
  obtain ⟨a, ha⟩ := ho
  have hx3 : x (4 * m - 1) 3 = 2 * m - 1 := by
    have hp : (1 + (4 * m - 1)) % 2 ≠ 1 := by omega
    have hle : 1 ≤ 4 * m - 1 := by omega
    simp only [x, step, if_neg hp, max_eq_right hle, min_eq_left hle]
    omega
  have hx4 : x (4 * m - 1) 4 = m := by
    have hp : (4 * m - 1 + (2 * m - 1)) % 2 ≠ 1 := by omega
    have hle : 2 * m - 1 ≤ 4 * m - 1 := by omega
    change step (4 * m - 1) (x (4 * m - 1) 3) = m
    rw [hx3]
    simp only [step, if_neg hp, max_eq_left hle, min_eq_right hle]
    omega
  have hstep : step (2 * m - 1) m = step 1 m := by
    have hp₁ : (2 * m - 1 + m) % 2 ≠ 1 := by omega
    have hp₂ : (1 + m) % 2 ≠ 1 := by omega
    have hle : m ≤ 2 * m - 1 := by omega
    simp only [step, if_neg hp₁, if_neg hp₂, max_eq_left hle, min_eq_right hle,
      max_eq_right hm, min_eq_left hm]
    omega
  have hx5 : x (4 * m - 1) 5 = x m 3 := by
    change step (x (4 * m - 1) 3) (x (4 * m - 1) 4) = step 1 m
    rwa [hx3, hx4]
  have h := tails_eq (k := 3) (l := 1) (n := 4 * m - 1) (m := m)
    (show x (4 * m - 1) 4 = x m 2 from hx4) hx5 j
  rwa [show 3 + j + 1 = 4 + j by omega, show 1 + j + 1 = 2 + j by omega] at h

private theorem sum_step (a b : ℕ) (h : (a + b) % 2 = 1) :
    step a b = a + b := if_pos h

private theorem difference_step (a b : ℕ) (h : (a + b) % 2 ≠ 1) (hab : a ≤ b) :
    step a b = (b - a) / 2 := by
  simp only [step, if_neg h, max_eq_right hab, min_eq_left hab]

private theorem step_symm (a b : ℕ) : step a b = step b a := by
  simp [step, Nat.add_comm, max_comm, min_comm]

private theorem advance_even_pair {n i a b : ℕ} (ha : Odd a)
    (h0 : x n (i + 1) = a) (h1 : x n (i + 2) = 2 * b) :
    x n (i + 4) = a + 4 * b ∧ x n (i + 5) = b := by
  obtain ⟨u, hu⟩ := ha
  have h2 : x n (i + 3) = a + 2 * b := by
    rw [x, h0, h1, sum_step _ _ (by omega)]
  have h3 : x n (i + 4) = a + 4 * b := by
    rw [show i + 4 = (i + 1) + 3 by omega, x, show i + 1 + 1 = i + 2 by omega,
      show i + 1 + 2 = i + 3 by omega, h1, h2, sum_step _ _ (by omega)]
    omega
  refine ⟨h3, ?_⟩
  rw [show i + 5 = (i + 2) + 3 by omega, x, show i + 2 + 1 = i + 3 by omega,
    show i + 2 + 2 = i + 4 by omega, h2, h3, difference_step _ _ (by omega) (by omega)]
  omega

private theorem advance_power (n k i a : ℕ) (ha : Odd a)
    (h0 : x n (i + 1) = a) (h1 : x n (i + 2) = 2 ^ k) :
    x n (i + 3 * k + 1) = a + 4 * (2 ^ k - 1) ∧ x n (i + 3 * k + 2) = 1 := by
  induction k generalizing i a with
  | zero => simpa using And.intro h0 h1
  | succ k ih =>
    have hpow : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
    have hb : 0 < (2 : ℕ) ^ k := by positivity
    have h1' : x n (i + 2) = 2 * 2 ^ k := h1.trans hpow
    obtain ⟨h2, h3⟩ := advance_even_pair ha h0 h1'
    have ha' : Odd (a + 4 * 2 ^ k) := by
      obtain ⟨u, hu⟩ := ha
      exact ⟨u + 2 * 2 ^ k, by omega⟩
    obtain ⟨h4, h5⟩ := ih (i + 3) (a + 4 * 2 ^ k) ha'
      (by simpa only [Nat.add_assoc] using h2)
      (by simpa only [Nat.add_assoc] using h3)
    constructor
    · rw [show i + 3 * (k + 1) + 1 = i + 3 + 3 * k + 1 by omega, h4, hpow]
      omega
    · rwa [show i + 3 * (k + 1) + 2 = i + 3 + 3 * k + 2 by omega]

private theorem initial_five (q : ℕ) (hq : 0 < q) :
    x (8 * q - 2) 6 = 6 * q - 1 ∧ x (8 * q - 2) 7 = q := by
  have h3 : x (8 * q - 2) 3 = 8 * q - 1 := by
    change step 1 (8 * q - 2) = _
    rw [sum_step _ _ (by omega)]
    omega
  have h4 : x (8 * q - 2) 4 = 16 * q - 3 := by
    change step (8 * q - 2) (x (8 * q - 2) 3) = _
    rw [h3, sum_step _ _ (by omega)]
    omega
  have h5 : x (8 * q - 2) 5 = 4 * q - 1 := by
    change step (x (8 * q - 2) 3) (x (8 * q - 2) 4) = _
    rw [h3, h4, difference_step _ _ (by omega) (by omega)]
    omega
  have h6 : x (8 * q - 2) 6 = 6 * q - 1 := by
    change step (x (8 * q - 2) 4) (x (8 * q - 2) 5) = _
    rw [h4, h5, step_symm (16 * q - 3), difference_step _ _ (by omega) (by omega)]
    omega
  refine ⟨h6, ?_⟩
  change step (x (8 * q - 2) 5) (x (8 * q - 2) 6) = _
  rw [h5, h6, difference_step _ _ (by omega) (by omega)]
  omega

/-- Starting at (1, 8*2^k - 2) reaches (1, 5*2^k - 3) after 3*k + 6 steps. -/
theorem even_descent (k : ℕ) :
    x (8 * 2 ^ k - 2) (3 * k + 7) = 1 ∧
    x (8 * 2 ^ k - 2) (3 * k + 8) = 5 * 2 ^ k - 3 := by
  have hq : 0 < (2 : ℕ) ^ k := by positivity
  obtain ⟨h0, h1⟩ := initial_five (2 ^ k) hq
  have ho : Odd (6 * 2 ^ k - 1) := ⟨3 * 2 ^ k - 1, by omega⟩
  obtain ⟨h2, h3⟩ := advance_power (8 * 2 ^ k - 2) k 5 (6 * 2 ^ k - 1) ho h0 h1
  have ha : x (8 * 2 ^ k - 2) (3 * k + 6) = 10 * 2 ^ k - 5 := by
    rw [show 3 * k + 6 = 5 + 3 * k + 1 by omega, h2]
    omega
  have hb : x (8 * 2 ^ k - 2) (3 * k + 7) = 1 := by
    rwa [show 3 * k + 7 = 5 + 3 * k + 2 by omega]
  refine ⟨hb, ?_⟩
  rw [show 3 * k + 8 = (3 * k + 5) + 3 by omega, x,
    show 3 * k + 5 + 1 = 3 * k + 6 by omega,
    show 3 * k + 5 + 2 = 3 * k + 7 by omega, ha, hb,
    step_symm (10 * 2 ^ k - 5), difference_step _ _ (by omega) (by omega)]
  omega

private theorem bounded_of_tails_eq {n m k l : ℕ}
    (h : ∀ j : ℕ, x n (k + j + 1) = x m (l + j + 1))
    (hm : ∃ B : ℕ, ∀ i : ℕ, x m (i + 1) ≤ B) :
    ∃ B : ℕ, ∀ i : ℕ, x n (i + 1) ≤ B := by
  obtain ⟨B, hB⟩ := hm
  let P := (Finset.range k).sup (fun i ↦ x n (i + 1))
  refine ⟨max B P, ?_⟩
  intro i
  by_cases hi : k ≤ i
  · rw [show i + 1 = k + (i - k) + 1 by omega, h]
    exact (hB _).trans (le_max_left _ _)
  · have hi' : i ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    exact (Finset.le_sup (f := fun j ↦ x n (j + 1)) hi').trans (le_max_right _ _)

/-- Boundedness for the remaining odd seeds. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → n % 8 ≠ 3 →
    ∃ B : ℕ, ∀ i : ℕ, OMA.S_oeis_a078466.x n (i + 1) ≤ B

/-- Boundedness for the remaining even seeds. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → (∀ k : ℕ, n ≠ 8 * 2 ^ k - 2) →
    ∃ B : ℕ, ∀ i : ℕ, OMA.S_oeis_a078466.x n (i + 1) ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a078466_R1.H1 := by
  intro hodd heven n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases Nat.even_or_odd n with he | ho
    · by_cases hpow : ∃ e : ℕ, n = 8 * 2 ^ e - 2
      · obtain ⟨e, rfl⟩ := hpow
        have hp : 0 < (2 : ℕ) ^ e := by positivity
        have hpos : 1 ≤ 5 * 2 ^ e - 3 := by omega
        have hlt : 5 * 2 ^ e - 3 < 8 * 2 ^ e - 2 := by omega
        obtain ⟨h0, h1⟩ := even_descent e
        have hs := tails_eq (k := 3 * e + 6) (l := 0) (m := 5 * 2 ^ e - 3)
          (show x (8 * 2 ^ e - 2) (3 * e + 6 + 1) = x (5 * 2 ^ e - 3) (0 + 1) from h0)
          (show x (8 * 2 ^ e - 2) (3 * e + 6 + 2) = x (5 * 2 ^ e - 3) (0 + 2) from h1)
        exact bounded_of_tails_eq hs (ih _ hlt hpos)
      · exact heven n hn he (fun e heq ↦ hpow ⟨e, heq⟩)
    · by_cases hr : n % 8 = 3
      · let m := 2 * (n / 8) + 1
        have hm : 1 ≤ m := by dsimp [m]; omega
        have hmo : Odd m := ⟨n / 8, rfl⟩
        have hlt : m < n := by dsimp [m]; omega
        have hnm : n = 4 * m - 1 := by dsimp [m]; omega
        have hs (j : ℕ) : x n (3 + j + 1) = x m (1 + j + 1) := by
          rw [hnm, show 3 + j + 1 = 4 + j by omega, show 1 + j + 1 = 2 + j by omega]
          exact odd_merge m hm hmo j
        exact bounded_of_tails_eq hs (ih m hlt hm)
      · exact hodd n hn ho hr

end OMA.R_oeis_a078466_R1_H1_R2
