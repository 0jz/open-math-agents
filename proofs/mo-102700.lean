import OMAStatements.S_mo_102700
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_102700.main) := by
  intro h
  have hL : OMA.S_mo_102700.LocallyStrictlyContractible (ULift Empty) := by
    intro p
    exact p.down.elim
  have hA : OMA.S_mo_102700.IsANR (ULift Empty) := h _ hL
  obtain ⟨U, -, -, r, -, -⟩ := hA PUnit (fun x => x.down.elim)
    (Topology.IsEmbedding.of_subsingleton _)
  exact (r PUnit.unit).down.elim
