import OMAStatements.S_oeis_a372287

open OMA.S_oeis_a372287 in
theorem OMA.solution : type_of% @OMA.S_oeis_a372287.main := by
  have hodd : ∀ x, 0 < x → oddPart x % 2 = 1 ∧ 0 < oddPart x := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro hx
      rw [oddPart]
      split_ifs with h
      · exact ih (x / 2) (by omega) (by omega)
      · omega
  have hfix : ∀ x, x % 2 = 1 → oddPart x = x := by
    intro x hx
    rw [oddPart, dif_neg (by omega)]
  have hhalf : ∀ x, 0 < x → x % 2 = 0 → oddPart x = oddPart (x / 2) := by
    intro x hx he
    rw [oddPart, dif_pos ⟨hx, he⟩]
  have hred : ∀ y, reduced y % 2 = 1 := fun y => (hodd (3 * y + 1) (by omega)).1
  have hr1 : reduced 1 = 1 := by
    unfold reduced
    rw [hhalf _ (by norm_num) (by norm_num)]
    rw [show (3 * 1 + 1) / 2 = 2 by norm_num, hhalf _ (by norm_num) (by norm_num)]
    exact hfix _ (by norm_num)
  have hB : ∀ x, 0 < x → ∃ t, collatzStep^[t] x = oddPart x := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro hx
      rw [oddPart]
      split_ifs with h
      · obtain ⟨t, ht⟩ := ih (x / 2) (by omega) (by omega)
        refine ⟨t + 1, ?_⟩
        rw [Function.iterate_succ_apply, collatzStep, if_pos h.2, ht]
      · exact ⟨0, rfl⟩
  have hC : ∀ m, m % 2 = 1 → ∃ t, collatzStep^[t] m = reduced m := by
    intro m hm
    obtain ⟨t, ht⟩ := hB (3 * m + 1) (by omega)
    refine ⟨t + 1, ?_⟩
    rw [Function.iterate_succ_apply, collatzStep, if_neg (by omega)]
    exact ht
  have hD : ∀ n m, m % 2 = 1 → ∃ t, collatzStep^[t] m = reduced^[n] m := by
    intro n
    induction n with
    | zero => intro m _; exact ⟨0, rfl⟩
    | succ n ih =>
      intro m hm
      obtain ⟨t1, ht1⟩ := hC m hm
      obtain ⟨t2, ht2⟩ := ih (reduced m) (hred m)
      refine ⟨t2 + t1, ?_⟩
      rw [Function.iterate_add_apply, ht1, ht2, Function.iterate_succ_apply]
  have hA : ∀ t x, 0 < x → collatzStep^[t] x = 1 → ∃ n, reduced^[n] (oddPart x) = 1 := by
    intro t
    induction t with
    | zero =>
      intro x _ h
      simp only [Function.iterate_zero, id] at h
      subst h
      exact ⟨0, hfix 1 (by norm_num)⟩
    | succ t ih =>
      intro x hx h
      rw [Function.iterate_succ_apply] at h
      by_cases he : x % 2 = 0
      · rw [collatzStep, if_pos he] at h
        obtain ⟨n, hn⟩ := ih (x / 2) (by omega) h
        exact ⟨n, by rw [hhalf x hx he]; exact hn⟩
      · rw [collatzStep, if_neg he] at h
        obtain ⟨n, hn⟩ := ih (3 * x + 1) (by omega) h
        refine ⟨n + 1, ?_⟩
        rw [hfix x (by omega), Function.iterate_succ_apply]
        exact hn
  constructor
  · intro hcol k hk
    obtain ⟨t, ht⟩ := hcol (2 * k - 1) (by omega)
    obtain ⟨n, hn⟩ := hA t (2 * k - 1) (by omega) ht
    rw [hfix _ (by omega)] at hn
    refine ⟨n + 1, by omega, ?_⟩
    unfold entry
    rw [show n + 1 - 1 = n by omega, hn, hr1]
  · intro hcol x hx
    obtain ⟨hmodd, hmpos⟩ := hodd x hx
    obtain ⟨n, hnpos, hn⟩ := hcol ((oddPart x + 1) / 2) (by omega)
    unfold entry at hn
    rw [show 2 * ((oddPart x + 1) / 2) - 1 = oddPart x by omega] at hn
    obtain ⟨t1, ht1⟩ := hB x hx
    obtain ⟨t2, ht2⟩ := hD n (oddPart x) hmodd
    have hn' : n = n - 1 + 1 := by omega
    rw [hn', Function.iterate_succ_apply'] at ht2
    have hro := hred ((reduced^[n - 1]) (oddPart x))
    have hcases : reduced ((reduced^[n - 1]) (oddPart x)) = 1 ∨
        reduced ((reduced^[n - 1]) (oddPart x)) = 3 ∨
        reduced ((reduced^[n - 1]) (oddPart x)) = 5 := by omega
    have h3 : ∃ t3, collatzStep^[t3] (reduced ((reduced^[n - 1]) (oddPart x))) = 1 := by
      rcases hcases with h | h | h
      · exact ⟨0, by rw [h]; rfl⟩
      · exact ⟨7, by rw [h]; decide⟩
      · exact ⟨5, by rw [h]; decide⟩
    obtain ⟨t3, ht3⟩ := h3
    refine ⟨t3 + (t2 + t1), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, ht1, ht2, ht3]
