import OMAStatements.S_mo_478461
import Mathlib

open CategoryTheory SimplexCategory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478461.main) := by
  intro h
  let a := SimplexCategory.σ (0 : Fin 2)
  let b := SimplexCategory.σ (0 : Fin 1)
  have hr := (h _ _ _ _ a a b b rfl).mp (by rfl)
  haveI hi : IsIso a := hr.2.1 _ a (𝟙 _) (𝟙 _) (by dsimp [a]; infer_instance) (by simp) (by simp)
  have hh := SimplexCategory.skeletal ⟨asIso a⟩
  have hn := congrArg SimplexCategory.len hh
  change 2 = 1 at hn
  omega
