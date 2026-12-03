import OMAStatements.S_mo_208168

theorem OMA.solution : type_of% @OMA.S_mo_208168.main := by
  intro n L h hh
  let Φ : Fin (2 * n + 1) → ℝ → ℝ := fun q t => if q = 0 then t else 0
  refine ⟨Φ, fun _ p => h p, ?_, fun _ p => hh p, ?_⟩
  · intro q
    by_cases hq : q = 0
    · simp only [Φ, hq, if_true]
      exact LipschitzWith.mk_one fun _ _ => le_rfl
    · simpa only [Φ, if_neg hq] using (LipschitzWith.const' (α := ℝ) 0 (K := 1))
  · intro x
    calc
      (∑ q, Φ q (∑ p, h p (x p))) = Φ 0 (∑ p, h p (x p)) := by
        apply Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)
        intro q _ hq
        simp only [Φ, if_neg hq]
      _ = ∑ p, h p (x p) := if_pos rfl
