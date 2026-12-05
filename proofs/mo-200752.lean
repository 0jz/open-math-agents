import OMAStatements.S_mo_200752
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_200752.main := by
  intro K X Y U _ _ _ _ _ _ _ _ f ι _ b x
  classical
  have hA : ∀ (t : TensorProduct K Y U) (φ : Module.Dual K U),
      (TensorProduct.rid K Y) (TensorProduct.map LinearMap.id (contractRight K U)
        (TensorProduct.assoc K Y U (Module.Dual K U) (t ⊗ₜ[K] φ)))
      = (TensorProduct.rid K Y) (TensorProduct.map LinearMap.id φ t) := by
    intro t φ
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y u => simp [contractRight_apply]
    | add t1 t2 h1 h2 => simp only [TensorProduct.add_tmul, map_add, h1, h2]
  have hB : coevaluation K U 1 = ∑ i, b i ⊗ₜ[K] b.coord i := by
    rw [coevaluation_apply_one]
    dsimp only
    calc ∑ j, (Module.Basis.ofVectorSpace K U) j ⊗ₜ[K] (Module.Basis.ofVectorSpace K U).coord j
        = ∑ j, (∑ i, b.repr ((Module.Basis.ofVectorSpace K U) j) i • b i)
            ⊗ₜ[K] (Module.Basis.ofVectorSpace K U).coord j := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [b.sum_repr]
      _ = ∑ j, ∑ i, b i ⊗ₜ[K] (b.coord i ((Module.Basis.ofVectorSpace K U) j)
            • (Module.Basis.ofVectorSpace K U).coord j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [TensorProduct.smul_tmul, Module.Basis.coord_apply]
      _ = ∑ i, ∑ j, b i ⊗ₜ[K] (b.coord i ((Module.Basis.ofVectorSpace K U) j)
            • (Module.Basis.ofVectorSpace K U).coord j) := Finset.sum_comm
      _ = ∑ i, b i ⊗ₜ[K] b.coord i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← TensorProduct.tmul_sum, Module.Basis.sum_dual_apply_smul_coord]
  rw [hB]
  simp only [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e1 : (TensorProduct.map f LinearMap.id)
      ((TensorProduct.assoc K X U (Module.Dual K U)).symm (x ⊗ₜ[K] (b i ⊗ₜ[K] b.coord i)))
      = f (x ⊗ₜ[K] b i) ⊗ₜ[K] b.coord i := by
    simp
  rw [e1]
  exact hA _ _
