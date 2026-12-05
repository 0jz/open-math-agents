import OMAStatements.S_mo_269372
import Mathlib

open TensorProduct WithConv

theorem OMA.conv_key (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    (f g : Module.Dual k H) (t : H ⊗[k] H) :
    LinearMap.mul' k k (TensorProduct.map f g t) =
      g ((TensorProduct.lid k H) (TensorProduct.map f LinearMap.id t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

theorem OMA.solution : type_of% @OMA.S_mo_269372.main := by
  intro k H _ _ _ _ f
  have hconv : ∀ (g : Module.Dual k H) (x : H),
      (toConv f * toConv g) x = g (OMA.S_mo_269372.regularComponent k H f x) := by
    intro g x
    rw [LinearMap.convMul_apply]
    exact OMA.conv_key k H f g (Coalgebra.comul x)
  constructor
  · unfold OMA.S_mo_269372.dualCoaction
    rw [LinearEquiv.symm_apply_eq]
    constructor
    · intro h x
      rw [h]
      simp
    · intro h
      ext x
      rw [h x]
      simp
  · constructor
    · intro h g
      ext x
      rw [hconv, h x]
      simp [mul_comm]
    · intro h x
      rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
      intro g
      have h1 := hconv g x
      rw [h g] at h1
      simp at h1 ⊢
      rw [← h1]
      ring
