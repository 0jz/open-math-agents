import OMAStatements.S_mo_147302
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.LinearAlgebra.Basis.VectorSpace

open scoped TensorProduct
open WithConv Coalgebra HopfAlgebra

namespace OMA.S_mo_147302

variable {K H : Type*} [Field K] [Ring H] [HopfAlgebra K H]

/-- Postcomposition by an algebra homomorphism preserves convolution. -/
private def postcompose {A B : Type*} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) : WithConv (H →ₗ[K] A) →* WithConv (H →ₗ[K] B) where
  toFun p := toConv (f.toLinearMap.comp p.ofConv)
  map_one' := by
    apply WithConv.ext
    ext a
    exact f.commutes (counit a)
  map_mul' p q := WithConv.ext (LinearMap.algHom_comp_convMul_distrib f p q)

/-- The antipode convolved on the right with the scalar-valued character. -/
private noncomputable def twistedAntipode (g : H →ₐ[K] K) : H →ₗ[K] H :=
  ((toConv (antipode K) : WithConv (H →ₗ[K] H)) *
    postcompose (Algebra.ofId K H) (toConv g.toLinearMap)).ofConv

private lemma twistedAntipode_mul (g : H →ₐ[K] K) (a b : H) :
    twistedAntipode g (a * b) = twistedAntipode g b * twistedAntipode g a := by
  let character := (Algebra.ofId K Hᵐᵒᵖ).comp g
  have hcomm (u v : H) : Commute (antipodeAlgHomOp K H u) (character v) :=
    (Algebra.commute_algebraMap_left (g v) (antipodeAlgHomOp K H u)).symm
  let anti : H →ₐ[K] Hᵐᵒᵖ :=
    (Algebra.TensorProduct.lift (antipodeAlgHomOp K H) character hcomm).comp
      (Bialgebra.comulAlgHom K H)
  have h (z : H) : MulOpposite.op (twistedAntipode g z) = anti z := by
    apply MulOpposite.unop_injective
    let r := Coalgebra.Repr.arbitrary K z
    change ((toConv (antipode K) : WithConv (H →ₗ[K] H)) *
      postcompose (Algebra.ofId K H) (toConv g.toLinearMap)) z =
        (MulOpposite.opLinearEquiv K).symm (anti z)
    rw [r.convMul_apply]
    simp only [anti, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← r.eq, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.TensorProduct.lift_tmul]
    change antipode K (r.left i) * algebraMap K H (g (r.right i)) =
      algebraMap K H (g (r.right i)) * antipode K (r.left i)
    exact (Algebra.commute_algebraMap_left _ _).symm.eq
  apply MulOpposite.op_injective
  rw [h, map_mul, MulOpposite.op_mul, h, h]

private lemma id_conv_twistedAntipode (g : H →ₐ[K] K) :
    toConv LinearMap.id * toConv (twistedAntipode g) =
      postcompose (Algebra.ofId K H) (toConv g.toLinearMap) := by
  change (toConv LinearMap.id : WithConv (H →ₗ[K] H)) *
    (toConv (antipode K) * postcompose (Algebra.ofId K H) (toConv g.toLinearMap)) = _
  rw [← mul_assoc, LinearMap.id_mul_antipode, one_mul]

private lemma twistedAntipode_rightInverse (g : H →ₐ[K] K) :
    ∃ q : WithConv (H →ₗ[K] H), toConv (twistedAntipode g) * q = 1 := by
  let q := postcompose (Algebra.ofId K H) (toConv (g.toLinearMap.comp (antipode K)))
  have h : toConv g.toLinearMap * toConv (g.toLinearMap.comp (antipode K)) = 1 := by
    have h' := congrArg (postcompose (H := H) g)
      (LinearMap.id_mul_antipode (R := K) (C := H))
    rw [map_mul, map_one] at h'
    exact h'
  refine ⟨q * toConv LinearMap.id, ?_⟩
  change (toConv (antipode K) * postcompose (Algebra.ofId K H) (toConv g.toLinearMap)) *
    (q * toConv LinearMap.id) = 1
  calc
    _ = toConv (antipode K) *
        ((postcompose (Algebra.ofId K H) (toConv g.toLinearMap) * q) *
          toConv LinearMap.id) := by simp only [mul_assoc]
    _ = 1 := by
      have hq : postcompose (Algebra.ofId K H) (toConv g.toLinearMap) * q = 1 := by
        change postcompose (Algebra.ofId K H) (toConv g.toLinearMap) *
          postcompose (Algebra.ofId K H) (toConv (g.toLinearMap.comp (antipode K))) = 1
        rw [← map_mul, h, map_one]
      rw [hq]
      rw [one_mul, LinearMap.antipode_mul_id]

/-- An eigenvector with nonzero character value yields a separability element over `K`. -/
private lemma exists_separabilityElement (g : H →ₐ[K] K) {x : H}
    (hx : ∀ a : H, a * x = g a • x) (hnz : g x ≠ 0) :
    ∃ e : H ⊗[K] H, LinearMap.mul' K H e = 1 ∧
      ∀ a : H, (a ⊗ₜ[K] (1 : H)) * e = e * ((1 : H) ⊗ₜ[K] a) := by
  let T := twistedAntipode g
  let D := TensorProduct.map (LinearMap.id : H →ₗ[K] H) T
  let E := D (comul (R := K) x)
  let left : H →ₐ[K] H ⊗[K] H := Algebra.TensorProduct.includeLeft
  let right : H →ₐ[K] H ⊗[K] H := Algebra.TensorProduct.includeRight
  let F : WithConv (H →ₗ[K] H ⊗[K] H) :=
    toConv ((LinearMap.mulRight K E).comp left.toLinearMap)
  let G : WithConv (H →ₗ[K] H ⊗[K] H) :=
    toConv ((LinearMap.mulLeft K E).comp right.toLinearMap)
  let B := postcompose right (toConv T)
  have hmul (a b : H) (z : H ⊗[K] H) :
      D ((a ⊗ₜ[K] b) * z) = left a * D z * right (T b) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
        simp [D, left, right, Algebra.TensorProduct.tmul_mul_tmul, T, twistedAntipode_mul]
    | add u v hu hv => simp [mul_add, add_mul, hu, hv]
  have hF (a : H) : (F * B) a = g a • E := by
    let r := Coalgebra.Repr.arbitrary K a
    calc
      (F * B) a = D (comul (R := K) (a * x)) := by
        rw [r.convMul_apply, Bialgebra.comul_mul, ← r.eq, Finset.sum_mul, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact (hmul (r.left i) (r.right i) (comul x)).symm
      _ = g a • E := by rw [hx, map_smul, map_smul]
  have hG (a : H) : (G * B) a = g a • E := by
    let r := Coalgebra.Repr.arbitrary K a
    calc
      (G * B) a = E * (postcompose right (toConv LinearMap.id * toConv T)) a := by
        rw [map_mul, r.convMul_apply, r.convMul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact mul_assoc E (right (r.left i)) (right (T (r.right i)))
      _ = g a • E := by
        rw [id_conv_twistedAntipode]
        change E * right (algebraMap K H (g a)) = g a • E
        rw [AlgHom.commutes, Algebra.smul_def, Algebra.commutes]
  have hFG : F = G := by
    -- Cancel the twisted antipode on the right in the convolution algebra.
    have h : F * B = G * B := by
      apply WithConv.ext
      ext a
      exact (hF a).trans (hG a).symm
    obtain ⟨q, hq⟩ := twistedAntipode_rightInverse g
    have hB : B * postcompose right q = 1 := by
      change postcompose right (toConv T) * postcompose right q = 1
      rw [← map_mul, hq, map_one]
    calc
      F = (F * B) * postcompose right q := by rw [mul_assoc, hB, mul_one]
      _ = G := by rw [h, mul_assoc, hB, mul_one]
  have hcentral (a : H) : (a ⊗ₜ[K] (1 : H)) * E = E * ((1 : H) ⊗ₜ[K] a) :=
    congrArg (fun f : WithConv (H →ₗ[K] H ⊗[K] H) => f a) hFG
  refine ⟨(g x)⁻¹ • E, ?_, fun a => ?_⟩
  · have hm : LinearMap.mul' K H E = algebraMap K H (g x) :=
      congrArg (fun f : WithConv (H →ₗ[K] H) => f x) (id_conv_twistedAntipode g)
    rw [map_smul, hm, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hnz, map_one]
  · rw [mul_smul_comm, smul_mul_assoc, hcentral]

/-- Average a vector-space retraction onto each left ideal to obtain a module retraction. -/
private lemma semisimple_of_separabilityElement (e : H ⊗[K] H)
    (hm : LinearMap.mul' K H e = 1)
    (hc : ∀ a : H, (a ⊗ₜ[K] (1 : H)) * e = e * ((1 : H) ⊗ₜ[K] a)) :
    IsSemisimpleRing H := by
  refine (isSemisimpleModule_iff H H).mpr ⟨fun P => ?_⟩
  let Q := P.restrictScalars K
  let p : H →ₗ[K] Q := Q.subtype.leftInverse
  let action : H →ₐ[K] Module.End K Q := Algebra.lsmul K K Q
  let evaluate (y : H) : H ⊗[K] H →ₗ[K] Q :=
    TensorProduct.lift (action.toLinearMap.compl₂ (p.comp (LinearMap.mulRight K y)))
  have evaluate_tmul (y a b : H) : evaluate y (a ⊗ₜ[K] b) = a • p (b * y) := rfl
  have evaluate_add (y w : H) (z : H ⊗[K] H) :
      evaluate (y + w) z = evaluate y z + evaluate w z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [evaluate_tmul, mul_add, smul_add]
    | add u v hu hv =>
      simp only [map_add, hu, hv]
      exact add_add_add_comm _ _ _ _
  have evaluate_left (a y : H) (z : H ⊗[K] H) :
      evaluate y ((a ⊗ₜ[K] (1 : H)) * z) = a • evaluate y z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, evaluate_tmul, mul_smul]
    | add u v hu hv => simp [mul_add, hu, hv, smul_add]
  have evaluate_right (a y : H) (z : H ⊗[K] H) :
      evaluate y (z * ((1 : H) ⊗ₜ[K] a)) = evaluate (a * y) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [Algebra.TensorProduct.tmul_mul_tmul, evaluate_tmul, mul_assoc]
    | add u v hu hv => simp [add_mul, hu, hv]
  let projection : H →ₗ[H] Q :=
    { toFun := fun y => evaluate y e
      map_add' := fun y w => evaluate_add y w e
      map_smul' := fun a y => by
        change evaluate (a * y) e = a • evaluate y e
        rw [← evaluate_right, ← hc, evaluate_left] }
  have evaluate_mem (y : Q) (z : H ⊗[K] H) :
      evaluate (y : H) z = LinearMap.mul' K H z • y := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have hp : p (b * (y : H)) = b • y :=
        Q.subtype.leftInverse_apply_of_inj Q.ker_subtype (b • y)
      rw [evaluate_tmul, hp, LinearMap.mul'_apply, mul_smul]
    | add u v hu hv => simp [hu, hv, add_smul]
  let retraction : H →ₗ[H] P := (P.restrictScalarsEquiv K).toLinearMap.comp projection
  refine ⟨LinearMap.ker retraction, LinearMap.isCompl_of_proj (fun y => ?_)⟩
  have hy : evaluate (y : H) e = (P.restrictScalarsEquiv K).symm y :=
    (evaluate_mem ((P.restrictScalarsEquiv K).symm y) e).trans (by rw [hm, one_smul])
  change (P.restrictScalarsEquiv K) (evaluate (y : H) e) = y
  rw [hy, LinearEquiv.apply_symm_apply]

end OMA.S_mo_147302

open OMA.S_mo_147302 in
theorem OMA.solution : type_of% @OMA.S_mo_147302.main := by
  intro K H _ _ _ hns
  rintro ⟨g, x, hx, hne⟩
  obtain ⟨e, hm, hc⟩ := exists_separabilityElement g hx hne
  exact hns (semisimple_of_separabilityElement e hm hc)
