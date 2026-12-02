import OMAStatements.S_mo_291809
import Mathlib

namespace OMA.W223g
open OMA.S_mo_291809 Set

noncomputable def V : Unit → ℕ → Set Unit := fun _ _ => univ

theorem hloc : localBase V := by
  refine ⟨fun x n => ⟨isOpen_univ, mem_univ _, subset_univ _⟩, ?_⟩
  intro x O _ hx
  refine ⟨0, ?_⟩
  intro y _
  have : y = x := Subsingleton.elim _ _
  rw [this]; exact hx

theorem hX : cellularBound Unit 1 := by
  intro F hF _
  rw [Cardinal.le_one_iff_subsingleton]
  constructor
  rintro ⟨s, hs⟩ ⟨t, ht⟩
  apply Subtype.ext
  show s = t
  have h1 : ∀ s : Set Unit, s.Nonempty → s = univ := by
    intro s ⟨x, hx⟩
    ext y
    have : y = x := Subsingleton.elim _ _
    simp [this, hx]
  rw [h1 s (hF s hs).2, h1 t (hF t ht).2]

theorem notA : (((), [0]) : Unit × List ℕ) ∉ basic V 0 ((), [1]) := by
  intro h
  rcases h with h | ⟨x, t, -, -, -, h⟩
  · simp at h
  · simp at h

theorem disj : Disjoint (basic V 0 ((), [0])) (basic V 0 ((), [1])) := by
  rw [Set.disjoint_left]
  intro a ha hb
  rcases ha with ha | ⟨x, t, -, -, -, ha⟩ <;> rcases hb with hb | ⟨y, s, -, -, -, hb⟩ <;>
    · rw [ha] at hb
      simp at hb

theorem aux : ¬ claim := by
  intro h
  have h1 := (h Unit V hloc 1).mp hX
  letI : TopologicalSpace (Unit × List ℕ) := reedTopology V
  have hne : basic V 0 ((), [0]) ≠ basic V 0 ((), [1]) := by
    intro he
    apply notA
    rw [← he]
    exact Or.inl rfl
  have h2 := h1 {basic V 0 ((), [0]), basic V 0 ((), [1])} (by
    intro s hs
    rcases hs with rfl | rfl
    · exact ⟨TopologicalSpace.GenerateOpen.basic _ ⟨0, _, rfl⟩, ⟨_, Or.inl rfl⟩⟩
    · exact ⟨TopologicalSpace.GenerateOpen.basic _ ⟨0, _, rfl⟩, ⟨_, Or.inl rfl⟩⟩) (by
    intro s hs t ht hst
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact absurd rfl hst
    · exact disj
    · exact disj.symm
    · exact absurd rfl hst)
  rw [Cardinal.le_one_iff_subsingleton] at h2
  have := h2.elim ⟨basic V 0 ((), [0]), Or.inl rfl⟩ ⟨basic V 0 ((), [1]), Or.inr rfl⟩
  exact hne (congrArg Subtype.val this)

end OMA.W223g

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291809.main) := OMA.W223g.aux
