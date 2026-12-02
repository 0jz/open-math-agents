import OMAStatements.S_mo_260813
import Mathlib

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma checked : ∀ m : Fin 1213, ¬ (1 ≤ m.val ∧ 245 * (245 * m.val % 1213) ≤ 1213 ∧ 245 * (1188 * m.val % 1213) ≤ 1213) := by
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260813.main) := by
  rintro ⟨m, h, hm, h₁, h₂⟩
  exact checked ⟨m, hm⟩ ⟨h, h₁, h₂⟩
