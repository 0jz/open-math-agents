import OMAStatements.S_mo_400910
import Mathlib
open CategoryTheory CategoryTheory.Limits Simplicial

private abbrev M := ModuleCat.of ℤ ℤ

private def u (j : SimplexCategoryᵒᵖ) : Opposite.op ⦋0⦌ ⟶ j := (SimplexCategory.const _ _ 0).op

private lemma uniq {j : SimplexCategoryᵒᵖ} (a b : Opposite.op ⦋0⦌ ⟶ j) : a = b := by apply Quiver.Hom.unop_inj; apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro x; exact Subsingleton.elim (α := Fin 1) _ _

private abbrev P : SimplicialObject (ModuleCat ℤ) := (Functor.const _).obj M

private lemma proj : Projective P := by
  constructor
  intro X Y f e he
  haveI : Projective M := by
    constructor
    intro A B p s hs
    obtain ⟨x,hx⟩ := (ModuleCat.epi_iff_surjective s).mp hs (p (1 : ℤ))
    refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A x), ?_⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change s.hom ((LinearMap.toSpanSingleton ℤ A x) z) = p.hom z
    rw [LinearMap.toSpanSingleton_apply, s.hom.map_smul, show s.hom x = p.hom 1 from hx, ← p.hom.map_smul]
    congr 1
    exact mul_one _
  haveI : Projective (P _⦋0⦌) := ‹Projective M›
  let g := Projective.factorThru (f.app (Opposite.op ⦋0⦌)) (e.app (Opposite.op ⦋0⦌))
  let t : P ⟶ X := { app := fun j => g ≫ X.map (u j), naturality := by intro i j a; change 𝟙 _ ≫ _ = _; rw [Category.id_comp, Category.assoc, ← X.map_comp, uniq (u i ≫ a) (u j)] }
  refine ⟨t, ?_⟩
  apply NatTrans.ext
  funext j
  change (g ≫ X.map (u j)) ≫ e.app j = f.app j
  rw [Category.assoc, e.naturality, ← Category.assoc, Projective.factorThru_comp]
  simpa using (f.naturality (u j)).symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400910.main) := by
  intro H
  obtain h | h := ((H _ P).mp proj).2 <;> obtain ⟨h⟩ := h
  all_goals
    have a := h.h_zero_comp_δ_zero 0
    have b := h.h_last_comp_δ_last 0
    simp [P, SimplicialObject.δ] at a b
    have bad : (𝟙 M : M ⟶ M) = 0 := by aesop
    have q := congrArg (fun k : M ⟶ M => k (1 : ℤ)) bad
    change (1 : ℤ) = 0 at q
    omega
