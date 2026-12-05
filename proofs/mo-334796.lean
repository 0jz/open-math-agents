import OMAStatements.S_mo_334796
import Mathlib

open OMA.S_mo_334796

theorem OMA.solution : type_of% @OMA.S_mo_334796.main := by
  intro F _ n _ c hc i s k t hk ht
  have hmono : ∀ (x : ZMod n) (b : ℕ), c x ≤ c (x + (b : ZMod n)) + b := by
    intro x b
    induction b with
    | zero => simp
    | succ b ih =>
      have h1 := (hc (x + (b : ZMod n))).2
      have h2 : x + ((b + 1 : ℕ) : ZMod n) = x + (b : ZMod n) + 1 := by
        rw [Nat.cast_succ, add_assoc]
      rw [h2]
      omega
  unfold viaProj
  congr 1
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_range]
  constructor
  · rintro ⟨j, a, b, l, hl, rfl⟩
    refine ⟨⟨l, ?_⟩, rfl⟩
    have h1 := hmono s b.val
    have hj : s + (b.val : ZMod n) = j := b.2.1
    rw [hj] at h1
    have h2 := a.2.2.2
    omega
  · rintro ⟨⟨l, hl⟩, rfl⟩
    have h3 := l.2.2.1
    have h4 := ht.2
    refine ⟨s, ⟨l.val, l.2.1, by omega, hl⟩, ⟨0, by simp, ht.1, by omega⟩, l, by simp, rfl⟩
