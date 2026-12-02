import OMAStatements.S_mo_418416
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_418416.main := by
  intro K L _ _ _ μ _ f C hm hb hc
  exact MeasureTheory.continuous_of_dominated hm (fun x => MeasureTheory.ae_of_all _ (hb x))
    (MeasureTheory.integrable_const C) (MeasureTheory.ae_of_all _ hc)
