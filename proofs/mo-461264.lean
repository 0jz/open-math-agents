import OMAStatements.S_mo_461264
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_461264.main := by
  intro n k hk hkn
  have hk0 : 0 < k := by omega
  constructor
  · intro hF
    by_contra hle
    have hle' : n ≤ k * k := by rw [← pow_two]; omega
    let c₁ : Fin n → Fin k := fun j => ⟨j.1 % k, Nat.mod_lt _ hk0⟩
    let c₂ : Fin n → Fin k := fun j => ⟨(j.1 / k + j.1 % k) % k, Nat.mod_lt _ hk0⟩
    have s₁ : Function.Surjective c₁ := by
      intro i
      refine ⟨⟨i.1, by omega⟩, ?_⟩
      apply Fin.ext
      simp [c₁, Nat.mod_eq_of_lt i.2]
    have s₂ : Function.Surjective c₂ := by
      intro i
      refine ⟨⟨i.1, by omega⟩, ?_⟩
      apply Fin.ext
      simp [c₂, Nat.mod_eq_of_lt i.2, Nat.div_eq_of_lt i.2]
    have hne : ¬ ∀ x y, (c₁ x = c₁ y ↔ c₂ x = c₂ y) := by
      intro h
      have h1 := (h ⟨0, by omega⟩ ⟨k, hkn⟩).1 (by
        apply Fin.ext; simp [c₁])
      have h2 := congrArg Fin.val h1
      simp [c₂, Nat.div_self hk0, Nat.mod_eq_of_lt (show 1 < k by omega)] at h2
    obtain ⟨x, y, hxy, e1, e2⟩ := hF c₁ c₂ s₁ s₂ hne
    apply hxy
    have e1' : x.1 % k = y.1 % k := congrArg Fin.val e1
    have e2' : (x.1 / k + x.1 % k) % k = (y.1 / k + y.1 % k) % k := congrArg Fin.val e2
    rw [e1'] at e2'
    have e3 : x.1 / k % k = y.1 / k % k := Nat.ModEq.add_right_cancel' _ e2'
    have hx : x.1 / k < k := Nat.div_lt_of_lt_mul (by have := x.2; omega)
    have hy : y.1 / k < k := Nat.div_lt_of_lt_mul (by have := y.2; omega)
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at e3
    apply Fin.ext
    rw [← Nat.div_add_mod x.1 k, ← Nat.div_add_mod y.1 k, e1', e3]
  · intro hlt c₁ c₂ _ _ _
    obtain ⟨x, y, hxy, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun x : Fin n => (c₁ x, c₂ x)) (by simp [pow_two] at hlt ⊢; exact hlt)
    exact ⟨x, y, hxy, congrArg Prod.fst h, congrArg Prod.snd h⟩

