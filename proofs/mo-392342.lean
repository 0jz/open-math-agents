import OMAStatements.S_mo_392342
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392342.main := by
  intro h
  have := h 1 {0} Bornology.isBounded_singleton (Set.singleton_nonempty _) (fun _ _ => 1)
    (fun _ => LipschitzWith.const' _) id (fun x hx => hx) (monotone_id.monotoneOn _)
    (convexOn_id (convex_Ici 0))
  have key : ∀ x : Fin 1 → Bool, |(if x 0 = true then (1:ℝ) else -1)| = 1 := by
    intro x; split <;> simp
  simp [key] at this
  norm_num at this
