import OMAStatements.S_mo_53505
import Mathlib

namespace W53505

open OMA.S_mo_53505

open Classical in
noncomputable def h : ℕ → ZMod 2 := fun n => if ∃ k : ℕ, n = 2 ^ k then 1 else 0

theorem per_mul (f : ℕ → ZMod 2) (m : ℕ) (hp : ∀ n, f (n + m) = f n) :
    ∀ t n, f (n + t * m) = f n := by
  intro t
  induction t with
  | zero => intro n; simp
  | succ t ih =>
    intro n
    have : n + (t + 1) * m = (n + t * m) + m := by ring
    rw [this, hp, ih]

theorem key (f : ℕ → ZMod 2) (hf : f ∈ periodic) (hs : f ∈ finSupp) : f = 0 := by
  obtain ⟨m, hm, hp⟩ := hf
  obtain ⟨N, hN⟩ := hs
  funext n
  have h1 := per_mul f m hp N n
  rw [Pi.zero_apply, ← h1]
  apply hN
  nlinarith

theorem per_add (f g : ℕ → ZMod 2) (hf : f ∈ periodic) (hg : g ∈ periodic) :
    f + g ∈ periodic := by
  obtain ⟨m, hm, hp⟩ := hf
  obtain ⟨m', hm', hp'⟩ := hg
  refine ⟨m * m', Nat.mul_pos hm hm', ?_⟩
  intro n
  have h1 := per_mul f m hp m' n
  have h2 := per_mul g m' hp' m n
  rw [Nat.mul_comm] at h1
  simp only [Pi.add_apply]
  rw [h1, h2]

theorem hc (x : ZMod 2) : x + x = 0 := by
  revert x; decide

theorem hh (p : ℕ → ZMod 2) (hp : p ∈ periodic) : p + h ∉ finSupp := by
  obtain ⟨m, hm, hp⟩ := hp
  rintro ⟨N, hN⟩
  have hlt : N + m < 2 ^ (N + m) := Nat.lt_two_pow_self
  have e1 := hN (2 ^ (N + m)) (by omega)
  have e2 := hN (2 ^ (N + m) + m) (by omega)
  simp only [Pi.add_apply] at e1 e2
  rw [hp] at e2
  have h1 : h (2 ^ (N + m)) = 1 := by
    unfold h
    rw [if_pos (show ∃ k : ℕ, 2 ^ (N + m) = 2 ^ k from ⟨N + m, rfl⟩)]
  have h2 : h (2 ^ (N + m) + m) = 0 := by
    unfold h
    rw [if_neg]
    rintro ⟨j, hj⟩
    rcases Nat.lt_or_ge (N + m) j with hlt' | hge
    · have : 2 ^ (N + m + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt'
      rw [pow_succ] at this
      omega
    · have : 2 ^ j ≤ 2 ^ (N + m) := Nat.pow_le_pow_right (by norm_num) hge
      omega
  rw [h1] at e1
  rw [h2] at e2
  have : (1 : ZMod 2) = 0 := by linear_combination e1 - e2
  exact absurd this (by decide)

theorem zero_per : (0 : ℕ → ZMod 2) ∈ periodic := ⟨1, le_refl 1, fun _ => rfl⟩

noncomputable def K : AddSubgroup (ℕ → ZMod 2) where
  carrier := {f | f ∈ periodic ∨ f + h ∈ periodic}
  zero_mem' := Or.inl zero_per
  add_mem' := by
    intro a b ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (per_add a b ha hb)
    · right
      have : a + b + h = a + (b + h) := by ring
      rw [this]; exact per_add _ _ ha hb
    · right
      have : a + b + h = (a + h) + b := by ring
      rw [this]; exact per_add _ _ ha hb
    · left
      have : a + b = (a + h) + (b + h) := by
        funext n
        simp only [Pi.add_apply]
        linear_combination (-1 : ZMod 2) * hc (h n)
      rw [this]; exact per_add _ _ ha hb
  neg_mem' := by
    intro a ha
    have : -a = a := by
      funext n
      simp only [Pi.neg_apply]
      linear_combination (-1 : ZMod 2) * hc (a n)
    show -a ∈ periodic ∨ -a + h ∈ periodic
    rw [this]; exact ha

theorem hh0 : h + h = 0 := by
  funext n
  simp only [Pi.add_apply, Pi.zero_apply]
  exact hc _

end W53505

theorem OMA.solution : type_of% @OMA.S_mo_53505.main := by
  refine ⟨W53505.key, W53505.K, ?_, ⟨W53505.h, ?_, ?_⟩, ?_⟩
  · intro f hf
    exact Or.inl hf
  · show W53505.h ∈ OMA.S_mo_53505.periodic ∨ W53505.h + W53505.h ∈ OMA.S_mo_53505.periodic
    right
    rw [W53505.hh0]; exact W53505.zero_per
  · intro hper
    apply W53505.hh _ hper
    rw [W53505.hh0]
    exact ⟨0, fun _ _ => rfl⟩
  · intro f hf hs
    rcases hf with hf | hf
    · exact W53505.key f hf hs
    · exfalso
      apply W53505.hh _ hf
      have : f + W53505.h + W53505.h = f := by
        rw [add_assoc, W53505.hh0, add_zero]
      rw [this]; exact hs
