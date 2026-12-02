import OMAStatements.S_mo_191677

open CategoryTheory Opposite

universe u

namespace OMA.YonedaExample

abbrev One : Type u := PUnit
abbrev Zero : Type u := PEmpty

abbrev Psh := (Type u)ᵒᵖ ⥤ Type u

def retract : Psh.{u} ⥤ Type u where
  obj F := F.obj (op One.{u}) × F.obj (op Zero.{u})
  map t := TypeCat.ofHom fun x => (t.app (op One.{u}) x.1, t.app (op Zero.{u}) x.2)
  map_id := by intro F; rfl
  map_comp := by intros; rfl

def component (X : Type u) : ((One.{u} ⟶ X) × (Zero.{u} ⟶ X)) ≃ X where
  toFun p := p.1 PUnit.unit
  invFun x := (TypeCat.ofHom (fun _ => x), TypeCat.ofHom PEmpty.elim)
  left_inv p := by
    apply Prod.ext
    · apply TypeCat.homEquiv.injective
      funext x
      cases x
      rfl
    · apply TypeCat.homEquiv.injective
      funext x
      exact x.elim
  right_inv _ := rfl

def retractIso : yoneda ⋙ retract.{u} ≅ 𝟭 (Type u) :=
  NatIso.ofComponents (fun X => (component X).toIso) (by
    intro X Y f
    apply TypeCat.homEquiv.injective
    funext p
    rfl)

lemma ignoresSecond {F : Psh.{u}} {X : Type u} (t : F ⟶ yoneda.obj X)
    (x : F.obj (op One.{u})) (y z : F.obj (op Zero.{u})) :
    (retract.map t ≫ retractIso.hom.app X) (x, y) =
      (retract.map t ≫ retractIso.hom.app X) (x, z) := rfl

lemma counter : ¬ S_mo_191677.AllYonedaRetractionsAreLeftAdjoints.{u} := by
  intro h
  obtain ⟨a, ha⟩ := h (Type u) retract retractIso
  let F : Psh.{u} := (Functor.const _).obj (ULift.{u} Bool)
  have ht := a.left_triangle_components F
  rw [ha] at ht
  have hp := ignoresSecond (a.unit.app F) (ULift.up false) (ULift.up false) (ULift.up true)
  rw [ht] at hp
  have hf : false = true := congrArg (fun p : retract.obj F => p.2.down) hp
  cases hf

end OMA.YonedaExample

theorem OMA.solution : type_of% @OMA.S_mo_191677.main := by
  exact OMA.YonedaExample.counter
