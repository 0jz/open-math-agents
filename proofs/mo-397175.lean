import OMAStatements.S_mo_397175
import Mathlib

lemma OMA.cont397175 (d k : ℕ) :
    Continuous (fun V : Matrix (Fin d) (Fin d) ℂ => OMA.S_mo_397175.tensorPower k V) := by
  unfold OMA.S_mo_397175.tensorPower
  refine continuous_pi fun a => continuous_pi fun b => ?_
  exact continuous_finsetProd _ fun r _ =>
    (continuous_apply (b r)).comp (continuous_apply (a r))

theorem OMA.solution : type_of% @OMA.S_mo_397175.main := by
  intro d k A D hD H
  constructor
  · intro hD'
    apply H.mp
    have hc : Continuous (fun V : OMA.S_mo_397175.unitaries d =>
        OMA.S_mo_397175.tensorPower k V.val) :=
      (OMA.cont397175 d k).comp continuous_subtype_val
    have hcl : IsClosed {V : OMA.S_mo_397175.unitaries d |
        A * OMA.S_mo_397175.tensorPower k V.val = OMA.S_mo_397175.tensorPower k V.val * A} :=
      isClosed_eq (continuous_const.matrix_mul hc) (hc.matrix_mul continuous_const)
    have hsub : D ⊆ {V : OMA.S_mo_397175.unitaries d |
        A * OMA.S_mo_397175.tensorPower k V.val = OMA.S_mo_397175.tensorPower k V.val * A} :=
      fun V hV => (hD' V hV).eq
    intro V
    have := hcl.closure_subset_iff.mpr hsub (hD.closure_eq ▸ Set.mem_univ V)
    exact this
  · intro hA V _
    exact H.mpr hA V
