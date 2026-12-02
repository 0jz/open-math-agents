import OMAStatements.S_mo_374323
import Mathlib

namespace OMA.W256

open CategoryTheory CategoryTheory.Limits Opposite Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen
open OMA.S_mo_374323

universe u

theorem lift374 {B : SSet.{u}} (m : ℕ) (b : Δ[m] ⟶ B) :
    ∃ b' : Δ[m] ⟶ decalage B, b' ≫ decalageProjection B = b := by
  let x : (decalage B).obj (op ⦋m⦌) := B.map (SimplexCategory.σ (0 : Fin (m+1))).op (SSet.yonedaEquiv b)
  refine ⟨SSet.yonedaEquiv.symm x, ?_⟩
  rw [SSet.yonedaEquiv_symm_comp]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change B.map (Quiver.Hom.op (show (⦋m⦌ : SimplexCategory) ⟶ ⦋m+1⦌ from
    SimplexCategory.Hom.mk (Fin.succOrderEmb (m + 1)).toOrderHom))
    (B.map (SimplexCategory.σ (0 : Fin (m+1))).op (SSet.yonedaEquiv b)) = _
  have h1 : (show (⦋m⦌ : SimplexCategory) ⟶ ⦋m+1⦌ from
      SimplexCategory.Hom.mk (Fin.succOrderEmb (m + 1)).toOrderHom) =
      SimplexCategory.δ 0 := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    rfl
  rw [h1, ← FunctorToTypes.map_comp_apply, ← op_comp]
  have h2 : SimplexCategory.δ (0 : Fin (m+2)) ≫ SimplexCategory.σ (0 : Fin (m+1)) = 𝟙 _ :=
    SimplexCategory.δ_comp_σ_self (i := 0)
  rw [h2]
  simp

theorem aux374 {X B F : SSet.{u}} (f : X ⟶ B) (_hB : SSet.KanComplex B) (hF : SSet.KanComplex F)
    (h : ∃ e : decalage B ⨯ F ≅ pullback (decalageProjection B) f,
      e.hom ≫ pullback.fst (decalageProjection B) f = prod.fst) : Fibration f := by
  obtain ⟨e, he⟩ := h
  have he' : e.inv ≫ prod.fst = pullback.fst (decalageProjection B) f := by
    rw [← he, Iso.inv_hom_id_assoc]
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A A' i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  constructor
  intro a b sq
  obtain ⟨b', hb'⟩ := lift374 (n+1) b
  let p : (Λ[n+1,k] : SSet) ⟶ pullback (decalageProjection B) f :=
    pullback.lift (Λ[n+1,k].ι ≫ b') a (by rw [Category.assoc, hb', sq.w])
  obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (p ≫ e.inv ≫ prod.snd)
  refine ⟨⟨⟨prod.lift b' σ ≫ e.hom ≫ pullback.snd _ _, ?_, ?_⟩⟩⟩
  · have h3 : Λ[n+1,k].ι ≫ prod.lift b' σ = p ≫ e.inv := by
      apply Limits.prod.hom_ext
      · rw [Category.assoc, prod.lift_fst, Category.assoc, he']
        exact (pullback.lift_fst _ _ _).symm
      · rw [Category.assoc, prod.lift_snd, Category.assoc]
        exact hσ.symm
    rw [← Category.assoc, h3, Category.assoc, Iso.inv_hom_id_assoc]
    exact pullback.lift_snd _ _ _
  · rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc e.hom, he,
      prod.lift_fst_assoc, hb']

end OMA.W256

theorem OMA.solution : type_of% @OMA.S_mo_374323.main := fun f hB hF h => OMA.W256.aux374 f hB hF h
