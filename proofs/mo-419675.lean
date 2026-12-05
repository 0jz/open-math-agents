import OMAStatements.S_mo_419675
import Mathlib

theorem OMA.aux419675 : ∀ κ a b : Fin 3, a ≠ κ → b ≠ κ →
    OMA.S_mo_419675.inc a b
      = (if b = κ + 1 then (0 : ℤ) else 1) - (if a = κ + 1 then (0 : ℤ) else 1) := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_419675.main := by
  intro D V F _ _ _ flip rot vertex face c outer hff hfne hv hface hc hout hin
  by_contra hcon
  push_neg at hcon
  choose k hk using hcon
  have key : ∀ h : D → ℤ, (∀ d, OMA.S_mo_419675.inc (c d) (c (rot (flip d)))
      = h (rot (flip d)) - h (flip d)) → False := by
    intro h hh
    have h1 : ∑ f : F, ∑ d : D,
        (if face d = f then OMA.S_mo_419675.inc (c d) (c (rot (flip d))) else 0)
        = ∑ d : D, OMA.S_mo_419675.inc (c d) (c (rot (flip d))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      simp
    have h2 : ∑ f : F, ∑ d : D,
        (if face d = f then OMA.S_mo_419675.inc (c d) (c (rot (flip d))) else 0)
        = ∑ d : D,
          (if face d = outer then OMA.S_mo_419675.inc (c d) (c (rot (flip d))) else 0) := by
      apply Finset.sum_eq_single outer
      · intro f _ hf
        exact hin f hf
      · intro hn
        exact absurd (Finset.mem_univ _) hn
    have h3 : ∑ d : D, OMA.S_mo_419675.inc (c d) (c (rot (flip d))) = 0 := by
      rw [Finset.sum_congr rfl (fun d _ => hh d)]
      rw [Equiv.sum_comp flip (fun e => h (rot e) - h e)]
      rw [Finset.sum_sub_distrib, Equiv.sum_comp rot h, sub_self]
    exact hout (by rw [← h2, h1, h3])
  apply key (fun e => if c e = k (vertex e) + 1 then 0 else 1)
  intro d
  have h4 := OMA.aux419675 (k (vertex (flip d))) (c (flip d)) (c (rot (flip d)))
    (hk _ _ rfl) (hk _ _ (hv _))
  rw [← hc d]
  simp only [hv]
  exact h4
