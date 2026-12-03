import OMAStatements.S_arxiv_2105_04147
import Mathlib

open OMA.S_arxiv_2105_04147

private lemma dj (a b : Set (List Bool)) : Disjoint (addBit false a) (addBit true b) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  cases he

private lemma step (a b c : Set (List Bool)) (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R]
    (hn : b ⊆ c ∨ c ⊆ b) :
    let x := addBit true (if P then b ∪ c else a)
    let y := addBit false (if Q then b else c ∪ a)
    let z := addBit false (if R then c else b ∪ a)
    Disjoint y x ∧ Disjoint z x ∧ (y ⊆ z ∨ z ⊆ y) := by
  refine ⟨dj .., dj .., ?_⟩
  norm_num [sameClass, IsFragment, addBit, partialWeights] at *
  grind

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04147.main := by
  intro ℓ F h i hi
  classical
  induction i with
  | zero =>
      dsimp [partialWeights]
      rcases F 0 with ⟨a,b⟩
      cases a <;> cases b <;> simp
  | succ i ih =>
      specialize ih (by omega)
      generalize he : partialWeights ℓ F i = t at ih ⊢
      rcases t with ⟨a,b,c⟩
      simp only [partialWeights, Nat.rec]
      simp only [partialWeights] at he
      rw [he]
      exact step a b c _ _ _ ih.2.2
