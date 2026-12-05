import OMAStatements.S_mo_93567
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_93567.main := by
  intro C _ _ A a _ _
  have key : ∀ (B : ℕ ⥤ C) (α : B ⟶ A),
      (∀ n : ℕ, IsPullback (B.map (homOfLE (Nat.le_succ n))) (α.app n) (α.app (n + 1))
        (A.map (homOfLE (Nat.le_succ n)))) →
      NatTrans.Equifibered α := by
    intro B α hs
    have aux : ∀ (i j : ℕ) (hle : i ≤ j), IsPullback (B.map (homOfLE hle)) (α.app i)
        (α.app j) (A.map (homOfLE hle)) := by
      intro i j hle
      induction j, hle using Nat.le_induction with
      | base =>
        have e : homOfLE (le_refl i) = 𝟙 i := Subsingleton.elim _ _
        rw [e, B.map_id, A.map_id]
        exact IsPullback.id_horiz _
      | succ j hij ih =>
        have e : homOfLE (Nat.le_succ_of_le hij) = homOfLE hij ≫ homOfLE (Nat.le_succ j) :=
          Subsingleton.elim _ _
        rw [e, B.map_comp, A.map_comp]
        exact ih.paste_horiz (hs j)
    intro i j f
    have hf : f = homOfLE (leOfHom f) := Subsingleton.elim _ _
    rw [hf]
    exact aux i j _
  constructor
  · intro hVK B b α f hcomm hs
    exact hVK b α f hcomm (key B α hs)
  · intro h B b α f hcomm heq
    exact h B b α f hcomm (fun n => heq _)
