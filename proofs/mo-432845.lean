import OMAStatements.S_mo_432845
import Mathlib

namespace OMA.W270

open CategoryTheory CategoryTheory.Limits OMA.S_mo_432845

universe u

noncomputable def T : VTopology (Type u) where
  covers U := {𝒰 | ∀ x : U, ∃ i, ∃ a : 𝒰.obj i, 𝒰.hom i a = x}
  iso_mem := by
    intro U V f hf x
    refine ⟨PUnit.unit, (inv f) x, ?_⟩
    have h := congrArg (fun k => k x) (IsIso.inv_hom_id f)
    exact h
  pullback_mem := by
    intro U V 𝒰 h𝒰 g
    refine ⟨fun i => pullback (𝒰.hom i) g, fun i => pullback.fst _ _, fun i => pullback.snd _ _,
      fun i => IsPullback.of_hasPullback _ _, ?_⟩
    intro v
    obtain ⟨i, a, ha⟩ := h𝒰 (g v)
    let l : (PUnit : Type u) ⟶ pullback (𝒰.hom i) g :=
      pullback.lift (TypeCat.ofHom (fun _ => a)) (TypeCat.ofHom (fun _ => v)) (by
        ext x
        simpa using ha)
    refine ⟨i, l PUnit.unit, ?_⟩
    have h : l ≫ pullback.snd _ _ = TypeCat.ofHom (fun _ => v) := pullback.lift_snd _ _ _
    have h2 := congrArg (fun k => k PUnit.unit) h
    simpa using h2
  comp_mem := by
    intro U 𝒰 h𝒰 𝒱 h𝒱 x
    obtain ⟨i, a, ha⟩ := h𝒰 x
    obtain ⟨j, b, hb⟩ := h𝒱 i a
    refine ⟨⟨i, j⟩, b, ?_⟩
    simp [hb, ha]

theorem aux.{v} : ¬ (∀ (C : Type (v+1)) [Category.{v} C] [HasCoproducts.{v} C] (T : VTopology C),
    Equivalent T.covers (singletonCovers T)) := by
  intro H
  obtain ⟨h1, -⟩ := H (Type v) T.{v}
  let 𝒰 : Fam (ULift.{v} Bool) := ⟨ULift.{v} Bool, fun _ => PUnit, fun b => TypeCat.ofHom (fun _ => b)⟩
  have h𝒰 : 𝒰 ∈ T.{v}.covers (ULift.{v} Bool) := fun x => ⟨x, PUnit.unit, rfl⟩
  obtain ⟨𝒱, ⟨𝒲, h𝒲, rfl⟩, href⟩ := h1 _ 𝒰 h𝒰
  obtain ⟨j, h, hh⟩ := href PUnit.unit
  have key : ∀ b : ULift.{v} Bool, b = j := by
    intro b
    obtain ⟨i, a, ha⟩ := h𝒲 b
    have e1 := congrArg (fun k => k (Sigma.ι 𝒲.obj i a)) hh
    have e2 := congrArg (fun k => k a) (Sigma.ι_desc 𝒲.hom i)
    have e3 : (Sigma.desc 𝒲.hom) ((Sigma.ι 𝒲.obj i) a) = 𝒲.hom i a := e2
    have e4 : (𝒰.hom j) (h ((Sigma.ι 𝒲.obj i) a)) = (Sigma.desc 𝒲.hom) ((Sigma.ι 𝒲.obj i) a) := e1
    rw [← ha, ← e3, ← e4]
    rfl
  have := (key ⟨true⟩).trans (key ⟨false⟩).symm
  simp at this

end OMA.W270

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432845.main) := OMA.W270.aux
