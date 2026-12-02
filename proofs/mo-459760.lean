import OMAStatements.S_mo_459760
import Mathlib

namespace W241A
open CategoryTheory Opposite OMA.S_mo_459760

noncomputable def Mfun (G : Type) [Group G] : Simplices G ⥤ ModuleCat.{0} ℤ where
  obj X := ModuleCat.of ℤ (Fin (X.unop.fst.unop.len + 1) →₀ ℤ)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ f.unop.val.unop.toOrderHom)
  map_id X := by
    ext x : 2
    simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    rw [← Finsupp.lmapDomain_comp]
    rfl

end W241A

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_459760.main := by
  intro G _
  refine ⟨W241A.Mfun G, fun A ⟨e⟩ => ?_⟩
  let y0 : (nerve (SingleObj G)).obj (op (SimplexCategory.mk 0)) :=
    ComposableArrows.mk₀ (SingleObj.star G)
  let Y : OMA.S_mo_459760.Simplices G := op ⟨op (SimplexCategory.mk 0), y0⟩
  let X : OMA.S_mo_459760.Simplices G :=
    op ⟨op (SimplexCategory.mk 1), (nerve (SingleObj G)).map (SimplexCategory.σ 0).op y0⟩
  let f : X ⟶ Y := op ⟨(SimplexCategory.σ 0).op, rfl⟩
  have h0 : IsIso ((OMA.S_mo_459760.lastVertex G).map f) := IsIso.of_groupoid _
  have h1 : IsIso ((OMA.S_mo_459760.lastVertex G ⋙ A).map f) :=
    Functor.map_isIso A ((OMA.S_mo_459760.lastVertex G).map f)
  have h2 : IsIso ((W241A.Mfun G).map f) := (NatIso.isIso_map_iff e f).2 h1
  have hb := (ConcreteCategory.bijective_of_isIso ((W241A.Mfun G).map f)).1
  have : (Finsupp.single (0 : Fin 2) (1 : ℤ)) = Finsupp.single (1 : Fin 2) (1 : ℤ) := by
    apply hb
    change Finsupp.mapDomain _ _ = Finsupp.mapDomain _ _
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    congr 1
  have h := congrArg (fun v => v (0 : Fin 2)) this
  simp at h
