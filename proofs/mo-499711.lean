import OMAStatements.S_mo_499711
import Mathlib

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499711.main) := by
  intro h
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun a b => by ext i; exact i.elim0⟩
  obtain ⟨u, G, -, hw, -⟩ := h (EuclideanSpace ℝ (Fin 0)) volume Set.univ isOpen_univ
    (Set.finite_univ.isBounded) (fun _ => 1) (memLp_top_const 1)
  have ht : OMA.S_mo_499711.Test (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) (fun _ => (1:ℝ)) :=
    ⟨contDiff_const, HasCompactSupport.of_compactSpace _, Set.subset_univ _⟩
  have := hw _ ht
  have hg : ∀ x : EuclideanSpace ℝ (Fin 0),
      gradient (fun _ : EuclideanSpace ℝ (Fin 0) => (1:ℝ)) x = 0 := fun x => Subsingleton.elim _ _
  simp [hg] at this
  have h1 : (0:ENNReal) < volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) :=
    isOpen_univ.measure_pos volume Set.univ_nonempty
  have h2 : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) < ⊤ :=
    isCompact_univ.measure_lt_top
  have h3 : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 0))).real Set.univ :=
    ENNReal.toReal_pos h1.ne' h2.ne
  linarith
