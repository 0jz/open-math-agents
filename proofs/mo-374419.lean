import OMAStatements.S_mo_374419
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_374419.main := by
  intro A B F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  let b := Module.Free.chooseBasis B F
  let toBilin : F →ₗ[B] (M →ₗ[A] N) →ₗ[B] (M →ₗ[A] (F ⊗[B] N)) :=
    { toFun := fun f =>
        { toFun := fun g =>
            { toFun := fun m => f ⊗ₜ[B] (g m)
              map_add' := fun m₁ m₂ => by rw [map_add, TensorProduct.tmul_add]
              map_smul' := fun a m => by
                rw [map_smul, RingHom.id_apply, ← algebraMap_smul B a (g m),
                  TensorProduct.tmul_smul, algebraMap_smul] }
          map_add' := fun g₁ g₂ => by
            ext m
            simp [TensorProduct.tmul_add]
          map_smul' := fun r g => by
            ext m
            simp [TensorProduct.tmul_smul] }
      map_add' := fun f₁ f₂ => by
        ext g m
        simp [TensorProduct.add_tmul]
      map_smul' := fun r f => by
        ext g m
        simp [TensorProduct.smul_tmul] }
  let toLin : (F ⊗[B] (M →ₗ[A] N)) →ₗ[A] (M →ₗ[A] (F ⊗[B] N)) :=
    (TensorProduct.lift toBilin).restrictScalars A
  let coordMap : Module.Free.ChooseBasisIndex B F → (F ⊗[B] N) →ₗ[B] N := fun i =>
    TensorProduct.lift
      { toFun := fun f => (b.repr f i) • LinearMap.id
        map_add' := fun f₁ f₂ => by ext n; simp [add_smul]
        map_smul' := fun r f => by ext n; simp [mul_smul] }
  let invFun : (M →ₗ[A] (F ⊗[B] N)) → (F ⊗[B] (M →ₗ[A] N)) := fun φ =>
    ∑ i, (b i) ⊗ₜ[B] (((coordMap i).restrictScalars A).comp φ)
  have hleft : Function.LeftInverse invFun toLin := by
    intro x
    refine TensorProduct.induction_on x ?_ ?_ ?_
    · simp only [map_zero, invFun]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have h0 : ((coordMap i).restrictScalars A).comp (0 : M →ₗ[A] (F ⊗[B] N)) = 0 := by
        ext m; simp
      rw [h0, TensorProduct.tmul_zero]
    · intro f g
      have hcomp : ∀ i, ((coordMap i).restrictScalars A).comp (toLin (f ⊗ₜ[B] g)) =
          (b.repr f i) • g := by
        intro i
        ext m
        simp [toLin, toBilin, coordMap]
      simp only [invFun, hcomp, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.sum_repr]
    · intro x y hx hy
      have hadd : ∀ u v : M →ₗ[A] (F ⊗[B] N), invFun (u + v) = invFun u + invFun v := by
        intro u v
        simp only [invFun, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← TensorProduct.tmul_add]
        congr 1
        ext m
        simp
      rw [map_add, hadd, hx, hy]
  have hright : Function.RightInverse invFun toLin := by
    intro φ
    ext m
    have hsum_eval : ∀ t : F ⊗[B] N, (∑ i, (b i) ⊗ₜ[B] (coordMap i t)) = t := by
      intro t
      refine TensorProduct.induction_on t ?_ ?_ ?_
      · simp [TensorProduct.tmul_zero]
      · intro f n
        simp only [coordMap, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, LinearMap.id_apply, ← TensorProduct.smul_tmul,
          ← TensorProduct.sum_tmul, b.sum_repr]
      · intro t₁ t₂ ht₁ ht₂
        simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, ht₁, ht₂]
    have hlin : toLin (invFun φ) m = ∑ i, (b i) ⊗ₜ[B] (coordMap i (φ m)) := by
      simp only [invFun, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [toLin, toBilin]
    rw [hlin, hsum_eval]
  refine ⟨LinearEquiv.mk toLin invFun hleft hright, fun f g m => ?_⟩
  simp [toLin, toBilin]
