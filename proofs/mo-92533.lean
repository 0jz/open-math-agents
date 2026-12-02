import OMAStatements.S_mo_92533

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92533.main) := by
  intro h
  haveI hsub : Subsingleton (OMA.S_mo_92533.Rot 1) := by
    constructor
    intro R S
    have key : ∀ T : OMA.S_mo_92533.Rot 1, (T : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
      intro T
      have hdet := (Matrix.mem_specialOrthogonalGroup_iff.mp T.2).2
      ext i j
      fin_cases i; fin_cases j
      simpa [Matrix.det_unique] using hdet
    exact Subtype.ext ((key R).trans (key S).symm)
  let μ : Measure (OMA.S_mo_92533.Rot 1) := Measure.dirac 1
  haveI : μ.IsMulLeftInvariant := ⟨fun g => by
    have : (fun x : OMA.S_mo_92533.Rot 1 => g * x) = id := funext fun x => Subsingleton.elim _ _
    rw [this, Measure.map_id]⟩
  have := h 1 one_pos μ (fun _ => 0) (integrable_zero _ _ _)
    (fun ε hε => ⟨0, Fin.elim0, Fin.elim0, by simp [OMA.S_mo_92533.radial, hε]⟩) 0
  apply this
  simp [OMA.S_mo_92533.fourier]
