import Mathlib

/-! # About the saturation of the Littlewood Richardson coefficients for rational representations
https://mathoverflow.net/questions/272454

Use integral hives (the dual of honeycombs). In coordinates 0 ≤ i ≤ j ≤ n,
weights are the successive differences on the left, bottom and diagonal sides.
-/
namespace OMA.S_mo_272454
abbrev W (n : ℕ) := Fin n → ℤ
abbrev Grid := ℕ → ℕ → ℤ
def Rh (n : ℕ) (h : Grid) : Prop :=
  (∀ i j, i < j → j < n → h i j + h (i+1) (j+1) ≥ h (i+1) j + h i (j+1)) ∧
  (∀ i j, i ≤ j → j+2 ≤ n → h i (j+1) + h (i+1) (j+1) ≥ h i j + h (i+1) (j+2)) ∧
  (∀ i j, i < j → j < n → h (i+1) j + h (i+1) (j+1) ≥ h i j + h (i+2) (j+1))
def Occ {n : ℕ} (a b c : W n) : Prop := ∃ h : Grid, Rh n h ∧ h 0 0 = 0 ∧
  ∀ k : Fin n, h 0 (k.val+1) - h 0 k.val = a k ∧
    h (k.val+1) n - h k.val n = b k ∧ h (k.val+1) (k.val+1) - h k.val k.val = c k

theorem main : ∀ n : ℕ, 0 < n →
  (∀ a b c : W n, Antitone a → Antitone b → Antitone c →
    (∀ k, 0 ≤ a k) → (∀ k, 0 ≤ b k) → (∀ k, 0 ≤ c k) →
    ∀ N : ℕ, 0 < N → (Occ a b c ↔ Occ (N • a) (N • b) (N • c))) →
  ∀ a b c : W n, Antitone a → Antitone b → Antitone c →
    ∀ N : ℕ, 0 < N → (Occ a b c ↔ Occ (N • a) (N • b) (N • c)) := by sorry
end OMA.S_mo_272454
