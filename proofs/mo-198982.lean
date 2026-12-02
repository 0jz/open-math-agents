import OMAStatements.S_mo_198982

open OMA.S_mo_198982

private lemma rule90_iter_edge :
    ∀ n : ℕ, (rule90^[n] single (n : ℤ) = true) ∧
      ∀ i : ℤ, (n : ℤ) < i → rule90^[n] single i = false
  | 0 => by
    constructor
    · simp [single]
    · intro i hi
      simp only [Function.iterate_zero, id_eq, single, decide_eq_false_iff_not]
      omega
  | n + 1 => by
    obtain ⟨h1, h2⟩ := rule90_iter_edge n
    constructor
    · rw [Function.iterate_succ_apply']
      simp only [rule90]
      have ha : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      have hb : (n : ℤ) < ((n + 1 : ℕ) : ℤ) + 1 := by omega
      rw [ha, h1, h2 _ hb]
      rfl
    · intro i hi
      rw [Function.iterate_succ_apply']
      simp only [rule90]
      have ha : (n : ℤ) < i - 1 := by omega
      have hb : (n : ℤ) < i + 1 := by omega
      rw [h2 _ ha, h2 _ hb]
      rfl

theorem OMA.solution : type_of% @OMA.S_mo_198982.main := by
  intro n hn heq
  have h1 := (rule90_iter_edge n).1
  rw [heq] at h1
  simp only [single, decide_eq_true_eq] at h1
  omega
