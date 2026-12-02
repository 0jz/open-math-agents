import OMAStatements.S_mo_381229
import Mathlib

namespace OMA.W216

theorem cm_mul_inv (F : ArithmeticFunction ℂ) (h1 : F 1 = 1)
    (hm : ∀ a b : ℕ, F (a * b) = F a * F b) :
    F * (ArithmeticFunction.pmul (ArithmeticFunction.moebius : ArithmeticFunction ℂ) F) = 1 := by
  ext n
  have key : (F * (ArithmeticFunction.pmul (ArithmeticFunction.moebius : ArithmeticFunction ℂ) F)) n
      = F n * (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
          (ArithmeticFunction.moebius : ArithmeticFunction ℂ)) n) := by
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have hx1 : x.1 ≠ 0 := by
      rintro h0; rw [h0, zero_mul] at hx; exact hx.2 hx.1.symm
    rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, if_neg hx1, ← hx.1, hm]
    push_cast
    ring
  rw [key, ArithmeticFunction.coe_zeta_mul_coe_moebius, ArithmeticFunction.one_apply]
  split_ifs with h
  · rw [h, h1, mul_one]
  · rw [mul_zero]

theorem cm_inv_eq (F g : ArithmeticFunction ℂ) (h1 : F 1 = 1)
    (hm : ∀ a b : ℕ, F (a * b) = F a * F b) (hg : F * g = 1) :
    g = ArithmeticFunction.pmul (ArithmeticFunction.moebius : ArithmeticFunction ℂ) F := by
  have h := cm_mul_inv F h1 hm
  calc g = (ArithmeticFunction.pmul (ArithmeticFunction.moebius : ArithmeticFunction ℂ) F * F) * g := by
        rw [mul_comm _ F, h, one_mul]
    _ = _ := by rw [mul_assoc, hg, mul_one]

open Classical in
noncomputable def P2 : ArithmeticFunction ℂ :=
  ⟨fun n => if ∃ k : ℕ, 2 ^ k = n then 1 else 0, by simp⟩

open Classical in
theorem P2_apply (n : ℕ) :
    P2 n = if ∃ k : ℕ, 2 ^ k = n then 1 else 0 := rfl

theorem pow2_mul_iff (a b : ℕ) : (∃ k : ℕ, 2 ^ k = a * b) ↔ (∃ k : ℕ, 2 ^ k = a) ∧ (∃ k : ℕ, 2 ^ k = b) := by
  constructor
  · rintro ⟨k, hk⟩
    have ha : a ∣ 2 ^ k := ⟨b, hk⟩
    have hb : b ∣ 2 ^ k := ⟨a, by rw [hk, mul_comm]⟩
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hb
    exact ⟨⟨i, hi.symm⟩, ⟨j, hj.symm⟩⟩
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨i + j, by rw [pow_add, hi, hj]⟩

theorem P2_mul (a b : ℕ) : P2 (a * b) = P2 a * P2 b := by
  rw [P2_apply, P2_apply, P2_apply, pow2_mul_iff]
  by_cases ha : ∃ k : ℕ, 2 ^ k = a <;> by_cases hb : ∃ k : ℕ, 2 ^ k = b <;> simp [ha, hb]

theorem P2_one : P2 1 = 1 := by
  rw [P2_apply, if_pos ⟨0, rfl⟩]

theorem P2_pow (k : ℕ) : P2 (2 ^ k) = 1 := by
  rw [P2_apply, if_pos ⟨k, rfl⟩]

end OMA.W216

theorem OMA.solution : type_of% @OMA.S_mo_381229.main := by
  refine ⟨?_, ?_⟩
  · intro f g h1 hm hfg hf
    rw [OMA.W216.cm_inv_eq f g h1 hm hfg]
    unfold OMA.S_mo_381229.AbsSummable at hf ⊢
    refine Summable.of_norm_bounded hf (fun n => ?_)
    rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.intCoe_apply, norm_norm, norm_mul]
    have : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    calc ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ * ‖f n‖ ≤ 1 * ‖f n‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = ‖f n‖ := one_mul _
  · refine ⟨ArithmeticFunction.pmul (ArithmeticFunction.moebius : ArithmeticFunction ℂ) OMA.W216.P2,
      OMA.W216.P2, ?_, ?_, ?_⟩
    · rw [mul_comm]
      exact OMA.W216.cm_mul_inv _ OMA.W216.P2_one OMA.W216.P2_mul
    · unfold OMA.S_mo_381229.AbsSummable
      apply summable_of_ne_finset_zero (s := {0, 1, 2})
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [ArithmeticFunction.pmul_apply, norm_eq_zero]
      rw [OMA.W216.P2_apply]
      split_ifs with h
      · obtain ⟨k, rfl⟩ := h
        have hk : 2 ≤ k := by
          rcases k with _ | _ | k
          · exact absurd rfl hn.2.1
          · exact absurd rfl hn.2.2
          · omega
        rw [ArithmeticFunction.intCoe_apply,
          ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by omega)]
        simp [show k ≠ 1 by omega]
      · rw [mul_zero]
    · unfold OMA.S_mo_381229.AbsSummable
      intro hs
      have h2 := hs.comp_injective (Nat.pow_right_injective (le_refl 2))
      have h3 : (fun k : ℕ => ‖OMA.W216.P2 (2 ^ k)‖) = fun _ => (1 : ℝ) := by
        funext k; rw [OMA.W216.P2_pow, norm_one]
      have h4 : Summable (fun _ : ℕ => (1 : ℝ)) := by
        rw [← h3]; exact h2
      rw [summable_const_iff] at h4
      exact one_ne_zero h4
