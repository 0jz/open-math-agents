import OMAStatements.S_mo_407892
import Mathlib

namespace OMA.W216B

abbrev L2 := lp (fun _ : ℕ => ℝ) 2

theorem memw : Memℓp (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have h : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa using this
  refine h.congr ?_
  intro n
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
  rw [show ((2 : ENNReal).toReal) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [div_pow, one_pow]

noncomputable def w : L2 := ⟨fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1), memw⟩

theorem w_apply (n : ℕ) : w n = (1 : ℝ) / ((n : ℝ) + 1) := rfl

theorem w_ne : w ≠ 0 := by
  intro h
  have := congrArg (fun f : L2 => f 0) h
  simp [w_apply] at this

noncomputable def v : L2 := ‖w‖⁻¹ • w

theorem v_norm : ‖v‖ = 1 := norm_smul_inv_norm w_ne

theorem v_apply (n : ℕ) : v n = ‖w‖⁻¹ * ((1 : ℝ) / ((n : ℝ) + 1)) := by
  simp [v, w_apply]

noncomputable def s : L2 := lp.single 2 0 (1 : ℝ)

theorem s_norm : ‖s‖ = 1 := by
  simp [s, lp.norm_single]

noncomputable def U : L2 ≃ₗᵢ[ℝ] L2 := (Submodule.span ℝ {s - v})ᗮ.reflection

theorem U_s : U s = v := Submodule.reflection_sub (by rw [s_norm, v_norm])

theorem U_v : U v = s := by
  rw [← U_s]
  exact Submodule.reflection_reflection _ s

noncomputable def b0 : HilbertBasis ℕ ℝ L2 := default

noncomputable def e : HilbertBasis ℕ ℝ L2 := HilbertBasis.ofRepr (U.trans b0.repr)

theorem inner_b0 (x : L2) (n : ℕ) : inner ℝ x (b0 n) = x n := by
  rw [real_inner_comm, ← b0.repr_apply_apply]
  rfl

theorem inner_e (x : L2) (n : ℕ) : inner ℝ x (e n) = (U x) n := by
  rw [real_inner_comm, ← e.repr_apply_apply]
  rfl

noncomputable def al (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem al_pos (n : ℕ) : 0 < al n := by unfold al; positivity

theorem al_sum : Summable (fun n => al n ^ 2) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  refine (this.congr ?_)
  intro n
  simp [al]

theorem key (f : ℕ → ℝ) (hf : Summable f) : Summable (fun n => f n * 1) := by
  simpa using hf

end OMA.W216B

open OMA.S_mo_407892 OMA.W216B in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407892.main) := by
  intro hmain
  obtain ⟨β, hβpos, hβsum, R, hR, hsub⟩ := hmain L2 e b0 al al_pos al_sum 1 one_pos
  have hfun : (fun n => (inner ℝ v (e n)) ^ 2 / (al n) ^ 2) =
      fun n => if n = 0 then (1 : ℝ) else 0 := by
    funext n
    rw [inner_e, U_v]
    rcases n with _ | n
    · simp [s, al]
    · simp [s, lp.single_apply]
  have hv : v ∈ ellipsoid e al 1 := by
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact (hasSum_ite_eq 0 (1 : ℝ)).summable
    · rw [hfun, (hasSum_ite_eq 0 (1 : ℝ)).tsum_eq]
  obtain ⟨hs, -⟩ := hsub hv
  simp only [inner_b0] at hs
  have habs : Summable (fun n => |v n|) := by
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) ?_ ((hβsum.add hs).div_const 2)
    intro n
    have hb := hβpos n
    have hb2 : 0 < β n ^ 2 := by positivity
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    have e1 : v n ^ 2 / β n ^ 2 * β n ^ 2 = v n ^ 2 := div_mul_cancel₀ _ hb2.ne'
    nlinarith [sq_nonneg (β n ^ 2 - |v n|), sq_abs (v n), e1, hb2]
  have hharm : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := by
    have := habs.mul_left ‖w‖
    refine this.congr ?_
    intro n
    have hw : 0 < ‖w‖ := norm_pos_iff.2 w_ne
    rw [v_apply, abs_mul, abs_of_pos (inv_pos.2 hw),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
    field_simp
  have h2 : Summable (fun n : ℕ => (fun m : ℕ => (1 : ℝ) / (m : ℝ)) (n + 1)) := by
    refine hharm.congr ?_
    intro n
    push_cast
    rfl
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h2)
