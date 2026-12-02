import OMAStatements.S_mo_227829
import Mathlib

theorem OMA.W251.unc : ¬ Countable (Multiplicative ℝ) := by
  intro h
  have : Countable ℝ := h
  exact not_countable (α := ℝ) this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227829.main) := by
  intro h
  let _ : TopologicalSpace (Multiplicative ℝ) := ⊥
  have : DiscreteTopology (Multiplicative ℝ) := ⟨rfl⟩
  obtain ⟨H, -, hc, -, hq, -⟩ := h (Multiplicative ℝ)
  have := hq 0
  have : DiscreteTopology (Multiplicative ℝ ⧸ H 0) := by
    rw [discreteTopology_iff_forall_isOpen]
    intro s
    exact isQuotientMap_quotient_mk'.isOpen_preimage.mp (isOpen_discrete _)
  have : Finite (Multiplicative ℝ ⧸ H 0) := finite_of_compact_of_discrete
  have : Countable (H 0) := (hc 0).to_subtype
  apply OMA.W251.unc
  exact (Subgroup.groupEquivQuotientProdSubgroup (s := H 0)).countable_iff.mpr inferInstance
