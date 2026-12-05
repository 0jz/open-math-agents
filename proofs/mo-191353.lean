import OMAStatements.S_mo_191353
import Mathlib

noncomputable def OMA.lawAux (p : ℕ → ℝ) : List Bool → ℝ
  | [] => 1
  | [_] => 1 / 2
  | b :: a :: w => OMA.lawAux p (a :: w) * (if b = a then 1 - p w.length else p w.length)

theorem OMA.lawAux_nonneg (p : ℕ → ℝ) (hp : ∀ n, 1 / 2 ≤ p n ∧ p n ≤ 1) :
    ∀ w, 0 ≤ OMA.lawAux p w := by
  intro w
  induction w with
  | nil => norm_num [OMA.lawAux]
  | cons b w ih =>
    cases w with
    | nil => norm_num [OMA.lawAux]
    | cons a w =>
      simp only [OMA.lawAux]
      refine mul_nonneg ih ?_
      have h1 := hp w.length
      split_ifs <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_191353.main := by
  refine ⟨OMA.lawAux, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    simp [OMA.lawAux]
  · intro p b a w
    simp only [OMA.lawAux]
  · intro p w hp
    refine ⟨OMA.lawAux_nonneg p hp w, ?_⟩
    cases w with
    | nil => norm_num [OMA.lawAux]
    | cons a w =>
      simp only [OMA.lawAux]
      cases a <;> simp <;> ring
  · intro w
    induction w with
    | nil => simp [OMA.lawAux]
    | cons b w ih =>
      cases w with
      | nil => simp [OMA.lawAux]
      | cons a w =>
        rw [List.isChain_cons_cons, ← ih]
        simp only [OMA.lawAux]
        by_cases h : b = a <;> simp [h]
  · intro w
    induction w with
    | nil => simp [OMA.lawAux]
    | cons b w ih =>
      cases w with
      | nil => simp [OMA.lawAux]
      | cons a w =>
        have h2 : (if b = a then 1 - (1 / 2 : ℝ) else 1 / 2) = 1 / 2 := by
          split_ifs <;> norm_num
        show OMA.lawAux (fun _ => 1 / 2) (a :: w) *
          (if b = a then 1 - (1 / 2 : ℝ) else 1 / 2) = (1 / 2 : ℝ) ^ ((a :: w).length + 1)
        rw [h2, ih, pow_succ]
  · refine ⟨fun n => 1 / 2 + 1 / 2 * (1 / ((n : ℝ) + 1)), by norm_num, ?_, ?_, ?_⟩
    · intro n
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hq : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have hq1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      constructor <;> linarith
    · intro m n hmn
      have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h1 : (m : ℝ) < n := by exact_mod_cast hmn
      have h2 : 1 / ((n : ℝ) + 1) < 1 / ((m : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      show 1 / 2 + 1 / 2 * (1 / ((n : ℝ) + 1)) < 1 / 2 + 1 / 2 * (1 / ((m : ℝ) + 1))
      linarith
    · have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)).const_add
        (1 / 2)
      rw [mul_zero, add_zero] at h
      exact h
