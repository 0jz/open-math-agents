import OMAStatements.S_mo_231738

open Filter Matrix OMA.S_mo_231738
open scoped Matrix Topology

namespace OMA.P_mo_231738

def vZ : Fin 4 → Fin 2 → ℤ := ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]

noncomputable def v : Fin 4 → Fin 2 → ℝ := fun a i => (vZ a i : ℝ)

theorem vZ_inj : Function.Injective vZ := by decide

theorem vZ_ne : ∀ a, vZ a ≠ 0 := by decide

theorem hv0 : v 0 = ![1, 0] := by
  funext i; simp only [v, show vZ 0 = ![1, 0] from rfl]; fin_cases i <;> simp
theorem hv1 : v 1 = ![0, 1] := by
  funext i; simp only [v, show vZ 1 = ![0, 1] from rfl]; fin_cases i <;> simp
theorem hv2 : v 2 = ![1, 1] := by
  funext i; simp only [v, show vZ 2 = ![1, 1] from rfl]; fin_cases i <;> simp
theorem hv3 : v 3 = ![1, -1] := by
  funext i; simp only [v, show vZ 3 = ![1, -1] from rfl]; fin_cases i <;> simp

end OMA.P_mo_231738

open OMA.P_mo_231738 in
theorem OMA.solution : type_of% @OMA.S_mo_231738.main := by
  intro h
  have hinj : Function.Injective v := by
    intro a b hab
    apply vZ_inj
    funext i
    have := congrFun hab i
    simp only [v] at this
    exact_mod_cast this
  have hne : ∀ a, v a ≠ 0 := by
    intro a ha
    apply vZ_ne a
    funext i
    have := congrFun ha i
    simp only [v, Pi.zero_apply] at this
    simpa using this
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x = x 0 • v 0 + x 1 • v 1 := by
      rw [hv0, hv1]; funext i; fin_cases i <;> simp
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hnp : ¬ Pairwise (fun a b => v a ⬝ᵥ v b = 0) := by
    intro hp
    have : v 0 ⬝ᵥ v 2 = 0 := hp (show (0 : Fin 4) ≠ 2 by decide)
    rw [hv0, hv2] at this
    norm_num [dotProduct, Fin.sum_univ_two] at this
  have hfix : step v (initial 2) = initial 2 := by
    ext i j
    simp only [step, Fin.sum_univ_four]
    rw [hv0, hv1, hv2, hv3]
    fin_cases i <;> fin_cases j <;>
      norm_num [initial, mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]
  obtain ⟨L, -, hLL, -, hT⟩ := h 2 4 (by norm_num) (by norm_num) v hinj hne hspan hnp
  have hconst : (fun k : ℕ => (step v)^[k] (initial 2)) = fun _ => initial 2 := by
    funext k; exact Function.iterate_fixed hfix k
  rw [hconst] at hT
  have hL : L = initial 2 := tendsto_nhds_unique hT tendsto_const_nhds
  subst hL
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hLL
  norm_num [initial, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at this
