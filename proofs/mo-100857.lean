import OMAStatements.S_mo_100857
import Mathlib

open OMA.S_mo_100857
open scoped TensorProduct

private lemma rep_iso_symm {H : Type} [Semiring H] [Algebra ℂ H] {A B : Rep H} (h : A.Iso B) :
    B.Iso A := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, fun h v => ?_⟩
  apply e.injective
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

private lemma rep_iso_trans {H : Type} [Semiring H] [Algebra ℂ H] {A B C : Rep H}
    (h1 : A.Iso B) (h2 : B.Iso C) : A.Iso C := by
  rcases h1 with ⟨e1, he1⟩
  rcases h2 with ⟨e2, he2⟩
  exact ⟨e1.trans e2, fun h v => by simp [he1, he2]⟩

private lemma tensor_rho_tmul {H : Type} [Semiring H] [Bialgebra ℂ H]
    (A B : Rep H) (h : H) (a : A.V) (b : B.V) :
    (A.tensor B).ρ h (a ⊗ₜ[ℂ] b) =
      ∑ i ∈ (Coalgebra.Repr.arbitrary ℂ h).index,
        A.ρ ((Coalgebra.Repr.arbitrary ℂ h).left i) a ⊗ₜ[ℂ]
        B.ρ ((Coalgebra.Repr.arbitrary ℂ h).right i) b := by
  let r := Coalgebra.Repr.arbitrary ℂ h
  have hcomul : Bialgebra.comulAlgHom ℂ H h = ∑ i ∈ r.index, r.left i ⊗ₜ[ℂ] r.right i := by
    change Coalgebra.comul (R := ℂ) h = _
    exact r.eq.symm
  change (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
    ((Algebra.TensorProduct.map A.ρ B.ρ) (Bialgebra.comulAlgHom ℂ H h))) (a ⊗ₜ[ℂ] b) = _
  rw [hcomul, map_sum, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
    TensorProduct.AlgebraTensorModule.map_tmul]

private lemma rep_iso_tensor {H : Type} [Semiring H] [Bialgebra ℂ H]
    {A₁ A₂ B₁ B₂ : Rep H} (h1 : A₁.Iso A₂) (h2 : B₁.Iso B₂) :
    (A₁.tensor B₁).Iso (A₂.tensor B₂) := by
  rcases h1 with ⟨e1, he1⟩
  rcases h2 with ⟨e2, he2⟩
  refine ⟨TensorProduct.congr e1 e2, fun h v => ?_⟩
  let f₁ : (A₁.V ⊗[ℂ] B₁.V) →ₗ[ℂ] (A₁.V ⊗[ℂ] B₁.V) := (A₁.tensor B₁).ρ h
  let f₂ : (A₂.V ⊗[ℂ] B₂.V) →ₗ[ℂ] (A₂.V ⊗[ℂ] B₂.V) := (A₂.tensor B₂).ρ h
  change TensorProduct.congr e1 e2 (f₁ v) = f₂ (TensorProduct.congr e1 e2 v)
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a b =>
    change TensorProduct.congr e1 e2 ((A₁.tensor B₁).ρ h (a ⊗ₜ[ℂ] b)) =
      (A₂.tensor B₂).ρ h (TensorProduct.congr e1 e2 (a ⊗ₜ[ℂ] b))
    rw [tensor_rho_tmul, TensorProduct.congr_tmul, tensor_rho_tmul, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [TensorProduct.congr_tmul, he1, he2]

private noncomputable def charOfOneDim {H : Type} [Semiring H] [Algebra ℂ H]
    (A : Rep H) (e : A.V ≃ₗ[ℂ] ℂ) : H →ₐ[ℂ] ℂ where
  toFun h := e (A.ρ h (e.symm 1))
  map_one' := by simp
  map_mul' h₁ h₂ := by
    have hact : ∀ (h : H) (v : A.V), A.ρ h v = e (A.ρ h (e.symm 1)) • v := by
      intro h v
      have hv : v = e v • e.symm 1 := by
        apply e.injective
        simp
      conv_lhs => rw [hv]
      rw [map_smul]
      have hv2 : A.ρ h (e.symm 1) = e (A.ρ h (e.symm 1)) • e.symm 1 := by
        apply e.injective
        simp
      conv_lhs => rw [hv2]
      rw [smul_smul, mul_comm, ← smul_smul, ← hv]
    simp only [map_mul, Module.End.mul_apply]
    rw [hact h₁, map_smul, smul_eq_mul]
  map_zero' := by simp
  map_add' h₁ h₂ := by simp
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one]

private lemma charOfOneDim_act {H : Type} [Semiring H] [Algebra ℂ H]
    (A : Rep H) (e : A.V ≃ₗ[ℂ] ℂ) (h : H) (v : A.V) :
    A.ρ h v = charOfOneDim A e h • v := by
  have hv : v = e v • e.symm 1 := by
    apply e.injective
    simp
  conv_lhs => rw [hv]
  rw [map_smul]
  have hv2 : A.ρ h (e.symm 1) = charOfOneDim A e h • e.symm 1 := by
    apply e.injective
    simp [charOfOneDim]
  conv_lhs => rw [hv2]
  rw [smul_smul, mul_comm, ← smul_smul, ← hv]

private lemma tensor_act_oneDim {H : Type} [Semiring H] [Bialgebra ℂ H]
    (A B : Rep H) (eA : A.V ≃ₗ[ℂ] ℂ) (eB : B.V ≃ₗ[ℂ] ℂ) (h : H) (a : A.V) (b : B.V) :
    (A.tensor B).ρ h (a ⊗ₜ[ℂ] b) =
      ((WithConv.toConv (charOfOneDim A eA).toLinearMap *
        WithConv.toConv (charOfOneDim B eB).toLinearMap).ofConv h) • (a ⊗ₜ[ℂ] b) := by
  rw [tensor_rho_tmul]
  have hconv := Coalgebra.Repr.convMul_apply (Coalgebra.Repr.arbitrary ℂ h)
    (WithConv.toConv (charOfOneDim A eA).toLinearMap)
    (WithConv.toConv (charOfOneDim B eB).toLinearMap)
  change _ = ((WithConv.toConv (charOfOneDim A eA).toLinearMap *
      WithConv.toConv (charOfOneDim B eB).toLinearMap) h) • (a ⊗ₜ[ℂ] b)
  rw [hconv, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [charOfOneDim_act A eA, charOfOneDim_act B eB,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
    smul_smul, mul_comm]
  rfl

private lemma unit_act {H : Type} [Semiring H] [Bialgebra ℂ H] (h : H) (c : ℂ) :
    (Rep.unit (H := H)).ρ h c = Coalgebra.counit (R := ℂ) h • c := by
  change (Algebra.ofId ℂ (Module.End ℂ ℂ) (Bialgebra.counitAlgHom ℂ H h)) c = _
  rw [Algebra.ofId_apply, Module.algebraMap_end_apply]
  rfl

private lemma tensor_iso_unit_iff {H : Type} [Semiring H] [Bialgebra ℂ H]
    (A B : Rep H) (eA : A.V ≃ₗ[ℂ] ℂ) (eB : B.V ≃ₗ[ℂ] ℂ) :
    (A.tensor B).Iso Rep.unit ↔
      WithConv.toConv (charOfOneDim A eA).toLinearMap *
        WithConv.toConv (charOfOneDim B eB).toLinearMap = 1 := by
  let eAB : (A.V ⊗[ℂ] B.V) ≃ₗ[ℂ] ℂ :=
    (TensorProduct.congr eA eB).trans (TensorProduct.lid ℂ ℂ)
  constructor
  · rintro ⟨e, he⟩
    let e' : (A.V ⊗[ℂ] B.V) ≃ₗ[ℂ] ℂ := e
    apply WithConv.ofConv_injective
    apply LinearMap.ext
    intro h
    have hv : e' ((A.tensor B).ρ h (eA.symm 1 ⊗ₜ[ℂ] eB.symm 1)) =
        (Rep.unit (H := H)).ρ h (e' (eA.symm 1 ⊗ₜ[ℂ] eB.symm 1)) :=
      he h (eA.symm 1 ⊗ₜ[ℂ] eB.symm 1)
    rw [tensor_act_oneDim A B eA eB, map_smul, unit_act] at hv
    have hne : e' (eA.symm 1 ⊗ₜ[ℂ] eB.symm 1) ≠ 0 := by
      intro hz
      have h0 : eA.symm 1 ⊗ₜ[ℂ] eB.symm 1 = 0 := e'.injective (hz.trans (map_zero e').symm)
      have h1 : eAB (eA.symm 1 ⊗ₜ[ℂ] eB.symm 1) = 0 := by rw [h0, map_zero]
      simp [eAB] at h1
    have hmul : ((WithConv.toConv (charOfOneDim A eA).toLinearMap *
        WithConv.toConv (charOfOneDim B eB).toLinearMap).ofConv h) *
        e' (eA.symm 1 ⊗ₜ[ℂ] eB.symm 1) =
        Coalgebra.counit (R := ℂ) h * e' (eA.symm 1 ⊗ₜ[ℂ] eB.symm 1) := by
      simpa [smul_eq_mul] using hv
    have heq := mul_right_cancel₀ hne hmul
    simpa [LinearMap.convOne_def] using heq
  · intro hconv
    refine ⟨eAB, fun h v => ?_⟩
    let f₁ : (A.V ⊗[ℂ] B.V) →ₗ[ℂ] (A.V ⊗[ℂ] B.V) := (A.tensor B).ρ h
    let f₂ : ℂ →ₗ[ℂ] ℂ := (Rep.unit (H := H)).ρ h
    change eAB (f₁ v) = f₂ (eAB v)
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul a b =>
      change eAB ((A.tensor B).ρ h (a ⊗ₜ[ℂ] b)) = (Rep.unit (H := H)).ρ h (eAB (a ⊗ₜ[ℂ] b))
      rw [tensor_act_oneDim A B eA eB, hconv, map_smul, unit_act]
      simp [LinearMap.convOne_def]

private lemma unit_tensor_iso {H : Type} [Semiring H] [Bialgebra ℂ H] (A : Rep H) :
    (Rep.unit.tensor A).Iso A := by
  refine ⟨TensorProduct.lid ℂ A.V, fun h => ?_⟩
  let f₁ : (ℂ ⊗[ℂ] A.V) →ₗ[ℂ] (ℂ ⊗[ℂ] A.V) := (Rep.unit.tensor A).ρ h
  let f₂ : A.V →ₗ[ℂ] A.V := A.ρ h
  change ∀ v : ℂ ⊗[ℂ] A.V, TensorProduct.lid ℂ A.V (f₁ v) = f₂ (TensorProduct.lid ℂ A.V v)
  intro v
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul c a =>
    have htmul : f₁ (c ⊗ₜ[ℂ] a) =
        ∑ i ∈ (Coalgebra.Repr.arbitrary ℂ h).index,
          (Coalgebra.counit (R := ℂ) ((Coalgebra.Repr.arbitrary ℂ h).left i) • c) ⊗ₜ[ℂ]
            A.ρ ((Coalgebra.Repr.arbitrary ℂ h).right i) a := by
      let r := Coalgebra.Repr.arbitrary ℂ h
      have hcomul : Bialgebra.comulAlgHom ℂ H h = ∑ i ∈ r.index, r.left i ⊗ₜ[ℂ] r.right i := by
        change Coalgebra.comul (R := ℂ) h = _
        exact r.eq.symm
      change (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
        ((Algebra.TensorProduct.map (Rep.unit (H := H)).ρ A.ρ)
          (Bialgebra.comulAlgHom ℂ H h))) (c ⊗ₜ[ℂ] a) = _
      rw [hcomul, map_sum, map_sum, LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply]
      exact congrArg (fun z : ℂ => z ⊗ₜ[ℂ] A.ρ (r.right i) a) (unit_act (r.left i) c)
    rw [htmul, TensorProduct.lid_tmul, map_sum]
    have hsum : ∑ i ∈ (Coalgebra.Repr.arbitrary ℂ h).index,
        Coalgebra.counit (R := ℂ) ((Coalgebra.Repr.arbitrary ℂ h).left i) •
          (Coalgebra.Repr.arbitrary ℂ h).right i = h :=
      Coalgebra.sum_counit_smul (Coalgebra.Repr.arbitrary ℂ h)
    calc
      ∑ i ∈ (Coalgebra.Repr.arbitrary ℂ h).index,
          TensorProduct.lid ℂ A.V
            ((Coalgebra.counit (R := ℂ) ((Coalgebra.Repr.arbitrary ℂ h).left i) • c) ⊗ₜ[ℂ]
              A.ρ ((Coalgebra.Repr.arbitrary ℂ h).right i) a)
          = ∑ i ∈ (Coalgebra.Repr.arbitrary ℂ h).index,
              (Coalgebra.counit (R := ℂ) ((Coalgebra.Repr.arbitrary ℂ h).left i) * c) •
                A.ρ ((Coalgebra.Repr.arbitrary ℂ h).right i) a := by
            apply Finset.sum_congr rfl
            intro i _
            rw [TensorProduct.lid_tmul, smul_eq_mul]
      _ = c • A.ρ (∑ i ∈ (Coalgebra.Repr.arbitrary ℂ h).index,
            Coalgebra.counit (R := ℂ) ((Coalgebra.Repr.arbitrary ℂ h).left i) •
              (Coalgebra.Repr.arbitrary ℂ h).right i) a := by
            rw [map_sum, LinearMap.sum_apply, Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
      _ = f₂ (c • a) := by
            rw [hsum]
            exact (map_smul (A.ρ h) c a).symm

theorem OMA.solution : type_of% @OMA.S_mo_100857.main := by
  rintro ⟨H, _, _, X, Xs, hXdim, hXsdim, _, hXsX, hnoniso⟩
  let eX : X.V ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq X.V ℂ (by simp [hXdim])
  let eXs : Xs.V ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq Xs.V ℂ (by simp [hXsdim])
  have hleft : WithConv.toConv (charOfOneDim Xs eXs).toLinearMap *
      WithConv.toConv (charOfOneDim X eX).toLinearMap = 1 :=
    (tensor_iso_unit_iff Xs X eXs eX).mp hXsX
  let ψ : WithConv (H →ₗ[ℂ] ℂ) :=
    WithConv.toConv ((charOfOneDim X eX).toLinearMap.comp (HopfAlgebra.antipode ℂ))
  have hright : WithConv.toConv (charOfOneDim X eX).toLinearMap * ψ = 1 := by
    apply WithConv.ofConv_injective
    apply LinearMap.ext
    intro h
    have hrepr := Coalgebra.Repr.convMul_apply (Coalgebra.Repr.arbitrary ℂ h)
      (WithConv.toConv (charOfOneDim X eX).toLinearMap) ψ
    have hant := HopfAlgebra.sum_mul_antipode_eq_smul (R := ℂ) (Coalgebra.Repr.arbitrary ℂ h)
    have hmap := congrArg (charOfOneDim X eX) hant
    simp only [map_sum, map_mul, map_smul, map_one, smul_eq_mul, mul_one] at hmap
    simpa [ψ, LinearMap.convOne_def] using hrepr.trans hmap
  have heq : WithConv.toConv (charOfOneDim Xs eXs).toLinearMap = ψ :=
    left_inv_eq_right_inv hleft hright
  have hXXs_conv : WithConv.toConv (charOfOneDim X eX).toLinearMap *
      WithConv.toConv (charOfOneDim Xs eXs).toLinearMap = 1 := by
    rw [heq]
    exact hright
  have hXXs : (X.tensor Xs).Iso Rep.unit :=
    (tensor_iso_unit_iff X Xs eX eXs).mpr hXXs_conv
  have h11 : ((X.tpow 1).tensor (Xs.tpow 1)).Iso Rep.unit := by
    change ((Rep.unit.tensor X).tensor (Rep.unit.tensor Xs)).Iso Rep.unit
    exact rep_iso_trans (rep_iso_tensor (unit_tensor_iso X) (unit_tensor_iso Xs)) hXXs
  have h00 : ((X.tpow 0).tensor (Xs.tpow 0)).Iso Rep.unit := by
    change (Rep.unit.tensor Rep.unit).Iso Rep.unit
    exact unit_tensor_iso Rep.unit
  have hiso : ((X.tpow 1).tensor (Xs.tpow 1)).Iso ((X.tpow 0).tensor (Xs.tpow 0)) :=
    rep_iso_trans h11 (rep_iso_symm h00)
  have hcontr := hnoniso 1 1 0 0 hiso
  omega
