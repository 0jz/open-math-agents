import OMAStatements.S_mo_291001
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291001.main := by
  intro K L _ _ _ hfin hn hdom
  have hA : IsArtinianRing (TensorProduct K L L) := IsArtinianRing.of_finite K _
  have hF : IsField (TensorProduct K L L) := IsArtinianRing.isField_of_isDomain _
  let m := Algebra.TensorProduct.lmul' (S := L) K
  have hsurj : Function.Surjective m := by
    intro a
    refine ⟨a ⊗ₜ[K] (1 : L), ?_⟩
    simp [m, Algebra.TensorProduct.lmul'_apply_tmul]
  have hinj : Function.Injective m := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    obtain ⟨y, hy⟩ := hF.mul_inv_cancel hne
    have := congrArg m hy
    rw [map_mul, hx, zero_mul, map_one] at this
    exact zero_ne_one this
  have e := LinearEquiv.ofBijective m.toLinearMap ⟨hinj, hsurj⟩
  have h1 := e.finrank_eq
  rw [Module.finrank_tensorProduct] at h1
  have : Module.finrank K L * Module.finrank K L = Module.finrank K L * 1 := by rw [mul_one]; exact h1
  have := Nat.eq_of_mul_eq_mul_left (by omega) this
  omega
