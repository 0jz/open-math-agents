import OMAStatements.S_mo_411878

namespace OMA.P_mo_411878

open OMA.S_mo_411878

theorem solution : type_of% @OMA.S_mo_411878.main := by
  intro a b A B hab hA0 hB0 hA hB
  have hstep : ∀ x y, step x y → (y.1 + y.2) % 2 = (x.1 + x.2 + 1) % 2 := by
    intro x y h
    rcases h with rfl | rfl | rfl | rfl <;> omega
  have hpar : ∀ n, ((B n).1 + (B n).2 - ((A n).1 + (A n).2)) % 2 = 1 := by
    intro n
    induction n with
    | zero => rw [hA0, hB0]; dsimp; omega
    | succ n ih =>
      have ha := hstep (A n) (A (n + 1)) (hA n)
      have hb := hstep (B n) (B (n + 1)) (hB n)
      omega
  intro n hEq
  have h := hpar n
  rw [hEq] at h
  omega


end OMA.P_mo_411878

theorem OMA.solution : type_of% @OMA.S_mo_411878.main :=
  OMA.P_mo_411878.solution
