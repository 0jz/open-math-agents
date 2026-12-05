import OMAStatements.S_mo_415363
import Mathlib

open CategoryTheory

universe u

theorem OMA415363_hom_ext {P Q : (Type u)ᵒᵖ} (a b : P ⟶ Q)
    (h : ∀ q : Q.unop, a.unop q = b.unop q) : a = b :=
  Quiver.Hom.unop_inj (ConcreteCategory.hom_ext _ _ h)

theorem OMA415363_part1 (C : Type u) [Category.{u} C] (X : C) :
    ¬ OMA.S_mo_415363.HasRepresentableLifts C X := by
  intro h
  obtain ⟨Y, f, i, -, -⟩ := h X (Set (Σ Y : C, (Y ⟶ X))) (fun _ => 𝟙 X)
  exact Function.cantor_injective (fun s => (⟨Y, i.symm s⟩ : Σ Y : C, (Y ⟶ X)))
    (fun s t hst => by
      have h2 : (⟨Y, i.symm s⟩ : Σ Y : C, (Y ⟶ X)) = ⟨Y, i.symm t⟩ := hst
      exact i.symm.injective (eq_of_heq (Sigma.mk.inj h2).2))

theorem OMA415363_part2 :
    OMA.S_mo_415363.HasRepresentableLifts (Type u)ᵒᵖ (Opposite.op (PUnit : Type u)) := by
  intro A Y' f'
  let pt : ∀ (Z : (Type u)ᵒᵖ), Z.unop → (Z ⟶ Opposite.op (PUnit : Type u)) :=
    fun Z z => (TypeCat.ofHom (fun _ : PUnit => z)).op
  let ev : ∀ (Z : (Type u)ᵒᵖ), (Z ⟶ Opposite.op (PUnit : Type u)) → Z.unop :=
    fun Z a => a.unop PUnit.unit
  have hpt_ev : ∀ (Z : (Type u)ᵒᵖ) (a : Z ⟶ Opposite.op (PUnit : Type u)),
      pt Z (ev Z a) = a := by
    intro Z a
    apply OMA415363_hom_ext
    intro q
    rfl
  have hev_pt : ∀ (Z : (Type u)ᵒᵖ) (z : Z.unop), ev Z (pt Z z) = z := fun Z z => rfl
  let f : A ⟶ Opposite.op Y' := (TypeCat.ofHom (fun y' : Y' => ev A (f' y'))).op
  refine ⟨Opposite.op Y', f,
    ⟨ev (Opposite.op Y'), pt (Opposite.op Y'), hpt_ev _, hev_pt _⟩, ?_, ?_⟩
  · intro a
    apply OMA415363_hom_ext
    intro q
    rfl
  · intro Z g v' hv
    refine ⟨(TypeCat.ofHom (fun z : Z.unop => ev (Opposite.op Y') (v' (pt Z z)))).op,
      ⟨?_, ?_⟩, ?_⟩
    · apply OMA415363_hom_ext
      intro z
      have h1 := hv (pt Z z)
      have h2 : ev A (f ≫ v' (pt Z z)) = ev A (g ≫ pt Z z) := by rw [h1]
      exact h2
    · intro a
      apply OMA415363_hom_ext
      intro q
      have h3 : pt Z (a.unop q) = a := hpt_ev Z a
      show (v' a).unop q = ev (Opposite.op Y') (v' (pt Z (a.unop q)))
      rw [h3]
    · rintro v2 ⟨h1, h2⟩
      apply OMA415363_hom_ext
      intro z
      show v2.unop z = ev (Opposite.op Y') (v' (pt Z z))
      rw [h2 (pt Z z)]
      rfl

theorem OMA.solution : type_of% @OMA.S_mo_415363.main :=
  ⟨fun C _ X => OMA415363_part1 C X, OMA415363_part2⟩
