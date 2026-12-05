import OMAStatements.S_mo_458265
import Mathlib

open CategoryTheory ProfiniteGrp OMA.S_mo_458265 in
theorem OMA.solution : type_of% @OMA.S_mo_458265.main := by
  intro G q g hq
  let f : InfiniteCyclic ⟶ GrpCat.of G := GrpCat.ofHom (zpowersHom G g)
  have hf1 : f (Multiplicative.ofAdd (1 : ℤ)) = g := by
    show g ^ (1 : ℤ) = g
    exact zpow_one g
  have key := ProfiniteCompletion.lift_eta f
  have h2 := ConcreteCategory.congr_hom key (Multiplicative.ofAdd (1 : ℤ))
  have h3 : (ProfiniteCompletion.lift f) generator = g := h2.trans hf1
  refine ⟨ProfiniteCompletion.lift f, ?_, h3⟩
  apply ProfiniteCompletion.lift_unique
  rw [Functor.map_comp, ← Category.assoc, key]
  apply GrpCat.hom_ext
  apply MonoidHom.ext_mint
  show q (f (Multiplicative.ofAdd (1 : ℤ))) = generator
  rw [hf1, hq]
