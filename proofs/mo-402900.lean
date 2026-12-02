import OMAStatements.S_mo_402900
import Mathlib

open OMA.S_mo_402900

private lemma residues (r : Fin 210) : (∀ s ∈ offsets, ∀ p ∈ ([2,3,5,7] : List ℕ), (r.val + s) % p ≠ 0) → r.val % 2 = 0 ∧ r.val % 3 = 1 ∧ r.val % 5 = 3 ∧ r.val % 7 = 1 := by
  revert r
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_402900.main := by
  intro m hm hs
  have h := residues ⟨m % 210, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have red (p : ℕ) (hp : p ∣ 210) : m % 210 % p = m % p := Nat.mod_mod_of_dvd _ hp
  simp only [red 2 (by decide), red 3 (by decide), red 5 (by decide), red 7 (by decide)] at h
  apply h
  intro s hs' p hp hz
  have hn := hs s hs'
  have spos : 0 < s := by simp [offsets] at hs'; omega
  simp at hp
  have hd : p ∣ 210 := by rcases hp with h|h|h|h <;> subst p <;> decide
  have hb : 1 < p ∧ p ≤ 7 := by omega
  rw [Nat.add_mod, red p hd, ← Nat.add_mod] at hz
  rcases hn.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hz) with h|h <;> omega
