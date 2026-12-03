import OMAStatements.S_mo_434486
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434486.main := fun _ hf hf' h =>
  convexOn_of_deriv2_nonneg convex_univ hf.continuous.continuousOn hf.differentiableOn
    hf'.differentiableOn (fun x _ => h x)
