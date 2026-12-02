import OMAStatements.S_mo_155365
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_155365.main := by
  intro C _ F
  refine ⟨⟨?_, ?_⟩, fun X Y => ⟨?_, ?_⟩⟩
  · rintro ⟨xb, xf⟩ ⟨yb, yf⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    have h3 : (⟨F.obj xb, xf⟩ : OMA.S_mo_155365.PointedCat) = ⟨F.obj xb, yf⟩ := h2
    simp only [Grothendieck.mk.injEq, heq_eq_eq, true_and] at h3
    subst h3
    rfl
  · rintro ⟨⟨c, ⟨D, d⟩⟩, h⟩
    dsimp at h
    subst h
    exact ⟨⟨c, d⟩, rfl⟩
  · rintro ⟨fb, ff⟩ ⟨gb, gf⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h

    subst h1
    have h3 : (⟨F.map fb, ff⟩ : Grothendieck.Hom ((OMA.S_mo_155365.comparison F).obj X)
      ((OMA.S_mo_155365.comparison F).obj Y)) = ⟨F.map fb, gf⟩ := h2
    simp only [Grothendieck.Hom.mk.injEq, heq_eq_eq, true_and] at h3
    subst h3
    rfl
  · rintro ⟨⟨b, ⟨gb, gf⟩⟩, h⟩
    dsimp at h
    subst h
    exact ⟨⟨b, gf⟩, rfl⟩
