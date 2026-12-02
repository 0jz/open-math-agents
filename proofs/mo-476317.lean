import OMAStatements.S_mo_476317
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_476317.main := by
  intro C _ _ _ _ _ U D X _ i _ d h
  let adj := tensorRightAdjunction (ᘁX) X
  have : (tensorRight X).IsRightAdjoint := ⟨_, ⟨adj⟩⟩
  have : PreservesLimitsOfSize.{0, 0} (tensorRight X) := adj.rightAdjoint_preservesLimits
  refine ⟨PreservesKernel.iso (tensorRight X) d ≪≫
    (kernelIsIsoComp (λ_ X).inv (d ▷ X)).symm, ?_⟩
  simp only [h, Iso.trans_hom, Iso.symm_hom, kernelIsIsoComp_inv, PreservesKernel.iso_hom,
    Category.assoc, kernel.lift_ι, IsIso.Iso.inv_inv]
  rw [← Category.assoc]
  congr 1
  exact kernelComparison_comp_ι d (tensorRight X)

