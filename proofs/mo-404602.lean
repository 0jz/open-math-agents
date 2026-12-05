import OMAStatements.S_mo_404602
import Mathlib

namespace OMA.S_mo_404602

def signRow (a b c : Bool) : Fin 4 → ℤ :=
  ![1, if a then -1 else 1, if b then -1 else 1, if c then -1 else 1]

def rowParity (r : Fin 4 → ℤ) : ℤ := r 1 * r 2 * r 3

lemma signRow_exists (r : Fin 4 → ℤ) (h : ∀ j, r j = 1 ∨ r j = -1)
    (h0 : r 0 = 1) : ∃ a b c, r = signRow a b c := by
  refine ⟨decide (r 1 = -1), decide (r 2 = -1), decide (r 3 = -1), ?_⟩
  funext j
  fin_cases j
  · exact h0
  · rcases h 1 with h | h <;> norm_num [signRow, h] <;> exact h
  · rcases h 2 with h | h <;> norm_num [signRow, h] <;> exact h
  · rcases h 3 with h | h <;> norm_num [signRow, h] <;> exact h

lemma signRow_class : ∀ a b c : Bool,
    (rowParity (signRow a b c) = 1 ∧ signRow a b c ∈ rows₁) ∨
    (rowParity (signRow a b c) = -1 ∧ signRow a b c ∈ rows₂) := by
  decide

lemma signRow_orth : ∀ a b c d e f : Bool,
    (∑ k, signRow a b c k * signRow d e f k) = 0 →
    rowParity (signRow a b c) = rowParity (signRow d e f) := by
  decide

lemma signRow_self : ∀ a b c : Bool, (∑ k, signRow a b c k * signRow a b c k) ≠ 0 := by
  decide

lemma rowSet_cards : rows₁.card ≤ 4 ∧ rows₂.card ≤ 4 := by
  decide

end OMA.S_mo_404602

open OMA.S_mo_404602

theorem OMA.solution : type_of% @OMA.S_mo_404602.main := by
  intro X hs h0 ho
  have hn (i : Fin 4) := signRow_exists (X i) (hs i) (h0 i)
  have hc (i : Fin 4) : (rowParity (X i) = 1 ∧ X i ∈ rows₁) ∨
      (rowParity (X i) = -1 ∧ X i ∈ rows₂) := by
    obtain ⟨a, b, c, h⟩ := hn i
    rw [h]
    exact signRow_class a b c
  have hp (i : Fin 4) : rowParity (X i) = rowParity (X 0) := by
    by_cases hi : i = 0
    · rw [hi]
    · have h := ho i 0 hi
      obtain ⟨a, b, c, ha⟩ := hn i
      obtain ⟨d, e, f, hd⟩ := hn 0
      rw [ha, hd] at h ⊢
      exact signRow_orth a b c d e f h
  have hinj : Function.Injective X := by
    intro i j h
    by_contra hij
    have hz := ho i j hij
    obtain ⟨a, b, c, hr⟩ := hn j
    rw [h, hr] at hz
    exact signRow_self a b c hz
  have hcard : (Finset.univ.image X).card = 4 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rcases hc 0 with h | h
  · left
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
      rcases hc i with hi | hi
      · exact hi.2
      · have he := (hp i).trans h.1
        rw [hi.1] at he
        norm_num at he
    · rw [hcard]
      exact rowSet_cards.1
  · right
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
      rcases hc i with hi | hi
      · have he := (hp i).trans h.1
        rw [hi.1] at he
        norm_num at he
      · exact hi.2
    · rw [hcard]
      exact rowSet_cards.2
