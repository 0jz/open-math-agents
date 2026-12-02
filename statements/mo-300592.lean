import Mathlib
/-! # (First) Bianchi Identities
https://mathoverflow.net/questions/300592

The short identity uses the ordered list obtained by deleting slot i from
slots 0 through p and inserting that slot at the front of the second block.
-/
namespace OMA.S_mo_300592
abbrev Slot (p : ℕ) := Fin (p+p)
structure DoubleForm (p : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] where
  val : MultilinearMap ℝ (fun _ : Slot p => V) ℝ
  alt : ∀ (x : Slot p → V) (a b : Slot p), a ≠ b → (a.val < p ↔ b.val < p) →
    val (x ∘ Equiv.swap a b) = -val x
  symm : ∀ (x : Slot p → V), val (fun j => x ⟨if j.val < p then j.val+p else j.val-p, by split <;> omega⟩) = val x
def deletion {p : ℕ} (hp : 0 < p) (i : Fin (p+1)) (j : Slot p) : Slot p :=
  ⟨if j.val < i.val then j.val else if j.val < p then j.val+1 else if j.val = p then i.val else j.val, by have := j.isLt; have := i.isLt; split_ifs <;> omega⟩
theorem main : ∀ (p : ℕ) (hp : 0 < p) (_even : Even p) (V : Type*) [AddCommGroup V] [Module ℝ V]
    (R : DoubleForm p V), (∀ x, ∑ i : Fin (p+1), (-1:ℝ)^(p-i.val) * R.val (x ∘ deletion hp i) = 0) →
    ∀ x, ∑ σ : Equiv.Perm (Slot p), ((Equiv.Perm.sign σ : ℤ) : ℝ) * R.val (x ∘ σ) = 0 := by sorry
end OMA.S_mo_300592
