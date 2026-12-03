import OMAStatements.S_arxiv_2507_14033
import Mathlib

private lemma mapCov {I J : Type} [PartialOrder I] [PartialOrder J] (e : I ≃o J) {a b : I} (h : a ⋖ b) : e a ⋖ e b := by
  apply CovBy.of_image e.symm.toOrderEmbedding
  simpa using h

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_14033.main := by
  intro I J _ _ _ _ _ _ _ _ e
  constructor
  · intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_cases hx : x = ⊥
      · simp [hx, grade_bot]
      · obtain ⟨y, _, hy⟩ := exists_le_covBy_of_lt (bot_lt_iff_ne_bot.mpr hx)
        have h1 := Nat.covBy_iff_add_one_eq.mp (hy.grade ℕ)
        have h2 := Nat.covBy_iff_add_one_eq.mp ((mapCov e hy).grade ℕ)
        rw [← h1, ← h2, ih y hy.lt]
  · apply Nat.card_congr
    exact { toFun := fun x => ⟨e x.1, by simpa using mapCov e x.2⟩
            invFun := fun y => ⟨e.symm y.1, by simpa using mapCov e.symm y.2⟩
            left_inv := by intro x; apply Subtype.ext; exact e.left_inv x.1
            right_inv := by intro y; apply Subtype.ext; exact e.right_inv y.1 }
