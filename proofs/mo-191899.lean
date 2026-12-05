import OMAStatements.S_mo_191899

open OMA.S_mo_191899

lemma mo191899_next_range {n : ℕ} (hn : 5041 ≤ n) (hl : logRange n) :
    logRange (n + 1) := by
  have h1 : (1 : ℝ) < (n : ℝ) := by
    exact_mod_cast (show 1 < n by omega)
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_succ n)
  exact lt_of_lt_of_le hl
    (Real.log_le_log (Real.log_pos h1) (Real.log_le_log (by linarith) hle))

lemma mo191899_attainable (n : ℕ) (hn : 5041 ≤ n) (hl : logRange n) (v : ℝ) :
    ∃ s : ℕ → ℝ, (robinCriterion s ↔ weakenedCriterion s) ∧ normalizedValue n (s n) = v := by
  let m := n + 1
  have hmn : m ≠ n := Nat.succ_ne_self n
  have hm : 5041 ≤ m := hn.trans (Nat.le_succ n)
  have hml : logRange m := mo191899_next_range hn hl
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    exact_mod_cast (show 1 < n by omega)
  have hm1 : (1 : ℝ) < (m : ℝ) := by
    exact_mod_cast (show 1 < m by omega)
  have hγ : 0 ≤ Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  let e := Real.exp Real.eulerMascheroniConstant
  let x := Real.log (m : ℝ) + Real.eulerMascheroniConstant
  let d (k : ℕ) := (k : ℝ) * Real.log (Real.log (k : ℝ))
  let D := (m : ℝ) * Real.log x
  have hDn : 0 < d n := mul_pos (by linarith) (lt_trans zero_lt_one hl)
  have hDm : 0 < d m := mul_pos (by linarith) (lt_trans zero_lt_one hml)
  have hlog : Real.log (Real.log (m : ℝ)) ≤ Real.log x :=
    Real.log_le_log (Real.log_pos hm1) (le_add_of_nonneg_right hγ)
  have hD : 0 < D := mul_pos (by linarith) (lt_of_lt_of_le (lt_trans zero_lt_one hml) hlog)
  let a := e * d m
  let b := (e + x / D) * D
  let s (k : ℕ) := if k = n then v * d n else max a b
  have hsm : s m = max a b := by simp [s, hmn]
  have hr : ¬ robinCriterion s := by
    intro hr
    have h := hr m hm
    change s m / d m < e at h
    exact (not_lt_of_ge ((le_div_iff₀ hDm).2 (hsm ▸ le_max_left a b))) h
  have hw : ¬ weakenedCriterion s := by
    intro hw
    have h := hw m hml
    change s m / D < e + x / D at h
    exact (not_lt_of_ge ((le_div_iff₀ hD).2 (hsm ▸ le_max_right a b))) h
  refine ⟨s, ⟨fun h => (hr h).elim, fun h => (hw h).elim⟩, ?_⟩
  change s n / d n = v
  simp only [s, if_pos rfl]
  exact (div_eq_iff hDn.ne').2 rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_191899.main) := by
  intro h
  obtain ⟨n, hn, hl, v, hv⟩ := h.2
  obtain ⟨s, hs, he⟩ := mo191899_attainable n hn hl v
  exact hv s hs he
