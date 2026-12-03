import OMAStatements.S_mo_486023
import Mathlib

open CategoryTheory CategoryTheory.Limits

private lemma epiEq {C : Type*} [Category C] [HasPushouts C] {A B : C} (f : A ⟶ B)
    (h : pushout.inl f f = pushout.inr f f) : Epi f := by
  constructor
  intro Z g k w
  let d : pushout f f ⟶ Z := (pushoutIsPushout f f).desc (PushoutCocone.mk g k w)
  have hg : pushout.inl f f ≫ d = g := by
    change pushout.inl f f ≫ (pushoutIsPushout f f).desc (PushoutCocone.mk g k w) = g
    exact (pushoutIsPushout f f).fac (PushoutCocone.mk g k w) WalkingSpan.left
  have hk : pushout.inr f f ≫ d = k := by
    change pushout.inr f f ≫ (pushoutIsPushout f f).desc (PushoutCocone.mk g k w) = k
    exact (pushoutIsPushout f f).fac (PushoutCocone.mk g k w) WalkingSpan.right
  calc
    g = pushout.inl f f ≫ d := hg.symm
    _ = pushout.inr f f ≫ d := by rw [h]
    _ = k := hk

theorem OMA.solution : type_of% @OMA.S_mo_486023.main := by
  intro T inst
  let U := Monad.forget T
  constructor
  · intro bal A B f hi hn
    by_contra! he
    have eqn : pushout.inl f f = pushout.inr f f := by
      apply Monad.Algebra.Hom.ext
      ext b
      exact he b
    haveI := epiEq f eqn
    haveI : Mono (U.map f) := (mono_iff_injective _).2 hi
    haveI : Mono f := U.mono_of_mono_map inferInstance
    haveI := isIso_of_mono_of_epi f
    exact hn ((isIso_iff_bijective (U.map f)).1 inferInstance).2
  · intro H
    constructor
    intro A B f hm hep
    haveI : Mono (U.map f) := inferInstance
    have hi := (mono_iff_injective (U.map f)).1 inferInstance
    have hs : Function.Surjective f.f := by
      by_contra hn
      obtain ⟨b, hb⟩ := H f hi hn
      have eqn := (cancel_epi f).1 (pushout.condition (f := f) (g := f))
      exact hb (congrArg (fun k : B ⟶ pushout f f => k.f b) eqn)
    haveI : IsIso (U.map f) := (isIso_iff_bijective _).2 ⟨hi, hs⟩
    exact isIso_of_reflects_iso f U
