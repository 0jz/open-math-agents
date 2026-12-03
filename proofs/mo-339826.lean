import OMAStatements.S_mo_339826

namespace OMA.P_mo_339826

open OMA.S_mo_339826

private lemma fin3_ne_iff (a b : Fin 3) (h : a ≠ b) : b = a + 1 ↔ a ≠ b + 1 := by
  fin_cases a <;> fin_cases b <;> simp_all

theorem solution :
    ∀ (V : Type) (G : SimpleGraph V), Nonempty (G.Coloring (Fin 3)) →
      ∃ O : V → V → Prop, IsOrientation G O ∧ ¬ HasBadCycle G O := by
  intro V G ⟨c⟩
  refine ⟨fun u v => G.Adj u v ∧ c v = c u + 1, ?_, ?_⟩
  · refine ⟨fun _ _ h => h.1, fun u v huv => ?_⟩
    have hne : c u ≠ c v := c.valid huv
    constructor
    · intro h ⟨_, hba⟩
      exact ((fin3_ne_iff (c u) (c v) hne).mp h.2) hba
    · intro hn
      refine ⟨huv, (fin3_ne_iff (c u) (c v) hne).mpr ?_⟩
      intro hba
      exact hn ⟨huv.symm, hba⟩
  · rintro ⟨p, x, _, hlast, hdir⟩
    have hcolor : ∀ k ≤ p, c (x (2 * k)) = c (x 0) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hlt : k < p := Nat.lt_of_succ_le hk
        have h1 : c (x (2 * k + 1)) = c (x (2 * k)) + 1 := (hdir k hlt).1.2
        have h2 : c (x (2 * k + 1)) = c (x (2 * k + 2)) + 1 := (hdir k hlt).2.2
        have heq : c (x (2 * k + 2)) = c (x (2 * k)) := add_right_cancel (h2.symm.trans h1)
        have hmul : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [hmul, heq]
        exact ih (Nat.le_of_lt hlt)
    exact c.valid hlast (hcolor p le_rfl)

end OMA.P_mo_339826

theorem OMA.solution : type_of% @OMA.S_mo_339826.main := OMA.P_mo_339826.solution
