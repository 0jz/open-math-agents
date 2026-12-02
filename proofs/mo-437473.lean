import OMAStatements.S_mo_437473
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_437473.main := by
  intro C _ T S φ
  constructor
  · rintro ⟨h1, h2⟩
    let f : MonadHom T S :=
      { app := fun X => φ.app X
        naturality := fun X Y g => φ.naturality g
        app_η := h1
        app_μ := fun X => by rw [h2 X, Category.assoc] }
    refine ⟨f, fun X => rfl, ?_⟩
    intro g hg
    apply MonadHom.ext
    funext X
    exact hg X
  · rintro ⟨f, hf, -⟩
    refine ⟨fun X => ?_, fun X => ?_⟩
    · have := f.app_η X
      rw [hf X] at this
      exact this
    · have := f.app_μ X
      rw [hf X, hf (S.obj X), Category.assoc] at this
      exact this
