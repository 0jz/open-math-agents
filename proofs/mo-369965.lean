import OMAStatements.S_mo_369965
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369965.main := by
  intro D _ Ω _ μ n X v t hv ht
  have key : ∀ (Y : Fin n → Ω → D) (ω : Ω),
      OMA.S_mo_369965.totalDirectDistance n X ω ≤ OMA.S_mo_369965.totalDetourDistance n X Y ω := by
    intro Y ω
    unfold OMA.S_mo_369965.totalDirectDistance OMA.S_mo_369965.totalDetourDistance
    exact Finset.sum_le_sum (fun i _ => dist_triangle _ _ _)
  refine ⟨fun Y _ => MeasureTheory.lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal (key Y ω)),
    ⟨fun i => X (Fin.castSucc i), ?_, ?_⟩⟩
  · intro i ω
    simp only [dist_self]
    positivity
  · congr 1
    funext ω
    congr 1
    simp [OMA.S_mo_369965.totalDetourDistance, OMA.S_mo_369965.totalDirectDistance]
