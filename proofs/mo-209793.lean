import OMAStatements.S_mo_209793
import Mathlib

theorem OMA.mo209793_iter (f g : ℝ → ℝ) (n : ℕ) :
    (OMA.S_mo_209793.mixed^[n]) (fun u v => f u * g v) =
      fun u v => iteratedDeriv n f u * iteratedDeriv n g v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext u v
    simp only [OMA.S_mo_209793.mixed, iteratedDeriv_succ]
    rw [show (fun w => deriv (fun v => iteratedDeriv n f w * iteratedDeriv n g v) v) =
        fun w => iteratedDeriv n f w * deriv (iteratedDeriv n g) v from
        funext fun w => congrFun (deriv_const_mul_field' (𝕜 := ℝ) (iteratedDeriv n f w) (v := iteratedDeriv n g)) v]
    exact deriv_mul_const_field (u := iteratedDeriv n f) (deriv (iteratedDeriv n g) v)

theorem OMA.solution : type_of% @OMA.S_mo_209793.main := by
  intro f g x y
  have key : ∀ n : ℕ, (OMA.S_mo_209793.mixed^[n]) (fun u v => f u * g v) x y =
      iteratedDeriv n f x * iteratedDeriv n g y := by
    intro n; rw [OMA.mo209793_iter]
  refine ⟨key, fun z hz => ?_⟩
  have h1 := (hasSum_nat_add_iff' 1).mpr hz
  simp only [Finset.range_one, Finset.sum_singleton, key, iteratedDeriv_zero] at h1
  have e1 : (fun n : ℕ => (-1 : ℝ)^(n + 1) / (n + 1).factorial *
        iteratedDeriv (n + 1) f x * iteratedDeriv (n + 1) g y) =
      fun n => (-1) ^ (n + 1) / ↑(n + 1).factorial * (iteratedDeriv (n + 1) f x * iteratedDeriv (n + 1) g y) := by
    funext n; ring
  rw [e1]
  simpa using h1

