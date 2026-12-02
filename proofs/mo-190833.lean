import OMAStatements.S_mo_190833

namespace OMA.Mo190833

open scoped TensorProduct
open Representation

variable {G M N : Type*} [Group G] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N]
variable (H : Subgroup G) (p : Representation ℚ G M) (q : Representation ℚ G N)

abbrev T (H : Subgroup G) (M N : Type*) [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] := (MonoidAlgebra ℚ (G ⧸ H) ⊗[ℚ] M) ⊗[ℚ] N

noncomputable def src : Representation ℚ G (T H M N) :=
  ((Representation.ofMulAction ℚ G (G ⧸ H)).tprod p).tprod q

noncomputable def dst : Representation ℚ H (M ⊗[ℚ] N) :=
  Representation.tprod (p.comp H.subtype) (q.comp H.subtype)

abbrev Src := Representation.Coinvariants (k := ℚ) (G := G) (V := T H M N) (src H p q)

abbrev Dst := Representation.Coinvariants (k := ℚ) (G := H) (V := M ⊗[ℚ] N) (dst H p q)

noncomputable abbrev mkS := Coinvariants.mk (k := ℚ) (G := G) (V := T H M N) (src H p q)

noncomputable abbrev mkD := Coinvariants.mk (k := ℚ) (G := H) (V := M ⊗[ℚ] N) (dst H p q)

lemma act_mul {V : Type*} [AddCommGroup V] [Module ℚ V]
    (r : Representation ℚ G V) (a b : G) (v : V) :
    r (a * b) v = r a (r b v) := by
  rw [map_mul]
  rfl

lemma dst_tmul (a : H) (m : M) (n : N) :
    dst H p q a (m ⊗ₜ[ℚ] n) = p (a : G) m ⊗ₜ[ℚ] q (a : G) n := by
  simp only [dst, Representation.tprod_apply, TensorProduct.map_tmul, MonoidHom.comp_apply]
  rfl

noncomputable def atRep (g : G) : M →ₗ[ℚ] N →ₗ[ℚ] Dst H p q :=
  (TensorProduct.mk ℚ M N).compr₂ (mkD H p q ∘ₗ TensorProduct.map (p g⁻¹) (q g⁻¹))

lemma atRep_apply (g : G) (m : M) (n : N) :
    atRep H p q g m n = mkD H p q (p g⁻¹ m ⊗ₜ[ℚ] q g⁻¹ n) := by
  simp [atRep]

noncomputable def atCoset (c : G ⧸ H) : M →ₗ[ℚ] N →ₗ[ℚ] Dst H p q :=
  Quotient.lift (s := QuotientGroup.leftRel H) (atRep H p q) (by
    intro x y h
    let a : H := ⟨x⁻¹ * y, QuotientGroup.leftRel_apply.mp h⟩
    have hy : y = x * (a : G) := by simp [a]
    apply LinearMap.ext
    intro m
    apply LinearMap.ext
    intro n
    simp only [atRep_apply, hy, mul_inv_rev, act_mul]
    have ha := Coinvariants.mk_self_apply (k := ℚ) (G := H) (V := M ⊗[ℚ] N)
      (dst H p q) a⁻¹ (p x⁻¹ m ⊗ₜ[ℚ] q x⁻¹ n)
    simpa only [dst_tmul, Subgroup.coe_inv] using ha.symm) c

lemma atCoset_mk (g : G) (m : M) (n : N) :
    atCoset H p q (g : G ⧸ H) m n = mkD H p q (p g⁻¹ m ⊗ₜ[ℚ] q g⁻¹ n) :=
  atRep_apply H p q g m n

lemma triples_ext {W : Type*} [AddCommMonoid W] [Module ℚ W]
    {f g : T H M N →ₗ[ℚ] W}
    (h : ∀ (c : G ⧸ H) (r : ℚ) (m : M) (n : N),
      f ((MonoidAlgebra.single c r ⊗ₜ[ℚ] m) ⊗ₜ[ℚ] n) =
      g ((MonoidAlgebra.single c r ⊗ₜ[ℚ] m) ⊗ₜ[ℚ] n)) : f = g := by
  apply TensorProduct.ext'
  intro z n
  have hn : (TensorProduct.curry f).flip n = (TensorProduct.curry g).flip n := by
    apply TensorProduct.ext'
    intro b m
    have hm : (TensorProduct.curry ((TensorProduct.curry f).flip n)).flip m =
        (TensorProduct.curry ((TensorProduct.curry g).flip n)).flip m := by
      apply MonoidAlgebra.lhom_ext'
      intro c
      apply LinearMap.ext
      intro r
      simpa using h c r m n
    simpa using LinearMap.congr_fun hm b
  simpa using LinearMap.congr_fun hn z

noncomputable def forwardRaw : T H M N →ₗ[ℚ] Dst H p q :=
  TensorProduct.lift (TensorProduct.lift
    ((Finsupp.linearCombination ℚ (atCoset H p q)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap))

lemma forwardRaw_single (g : G) (r : ℚ) (m : M) (n : N) :
    forwardRaw H p q ((MonoidAlgebra.single (g : G ⧸ H) r ⊗ₜ[ℚ] m) ⊗ₜ[ℚ] n) =
      r • mkD H p q (p g⁻¹ m ⊗ₜ[ℚ] q g⁻¹ n) := by
  simp [forwardRaw, atCoset_mk]

lemma src_single (a g : G) (r : ℚ) (m : M) (n : N) :
    src H p q a ((MonoidAlgebra.single (g : G ⧸ H) r ⊗ₜ[ℚ] m) ⊗ₜ[ℚ] n) =
      (MonoidAlgebra.single ((a * g : G) : G ⧸ H) r ⊗ₜ[ℚ] p a m) ⊗ₜ[ℚ] q a n := by
  simp only [src, Representation.tprod_apply, TensorProduct.map_tmul, Representation.ofMulAction_single]
  rfl

noncomputable def forward :=
  Coinvariants.lift (k := ℚ) (G := G) (V := T H M N) (src H p q) (forwardRaw H p q) (by
    intro a
    apply triples_ext H
    intro c r m n
    refine QuotientGroup.induction_on c ?_
    intro g
    simp [LinearMap.comp_apply, src_single, forwardRaw_single, mul_inv_rev, act_mul])

noncomputable def backwardRaw :=
  mkS H p q ∘ₗ TensorProduct.map
    (TensorProduct.mk ℚ (MonoidAlgebra ℚ (G ⧸ H)) M (MonoidAlgebra.single ((1 : G) : G ⧸ H) 1))
    (LinearMap.id : N →ₗ[ℚ] N)

lemma backwardRaw_tmul (m : M) (n : N) :
    backwardRaw H p q (m ⊗ₜ[ℚ] n) = mkS H p q
      ((MonoidAlgebra.single ((1 : G) : G ⧸ H) (1 : ℚ) ⊗ₜ[ℚ] m) ⊗ₜ[ℚ] n) := by
  simp [backwardRaw]

noncomputable def backward :=
  Coinvariants.lift (k := ℚ) (G := H) (V := M ⊗[ℚ] N) (dst H p q) (backwardRaw H p q) (by
    intro a
    apply TensorProduct.ext'
    intro m n
    have ha : ((↑a : G) : G ⧸ H) = ((1 : G) : G ⧸ H) :=
      (QuotientGroup.eq.mpr (by simpa using a.property) : ((1 : G) : G ⧸ H) = ((↑a : G) : G ⧸ H)).symm
    have h := Coinvariants.mk_self_apply (k := ℚ) (G := G) (V := T H M N) (src H p q) (a : G)
      ((MonoidAlgebra.single ((1 : G) : G ⧸ H) 1 ⊗ₜ[ℚ] m) ⊗ₜ[ℚ] n)
    simpa only [LinearMap.comp_apply, dst_tmul, backwardRaw_tmul, src_single, mul_one, ha] using h)

lemma forward_backward : (forward H p q) ∘ₗ (backward H p q) = LinearMap.id := by
  apply Coinvariants.hom_ext (k := ℚ) (G := H) (V := M ⊗[ℚ] N) (ρ := dst H p q)
  apply TensorProduct.ext'
  intro m n
  simp [forward, backward, backwardRaw_tmul, forwardRaw_single]

lemma backward_forward : (backward H p q) ∘ₗ (forward H p q) = LinearMap.id := by
  apply Coinvariants.hom_ext (k := ℚ) (G := G) (V := T H M N) (ρ := src H p q)
  apply triples_ext H
  intro c r m n
  refine QuotientGroup.induction_on c ?_
  intro g
  simp only [LinearMap.comp_apply, forward, backward, Coinvariants.lift_mk, forwardRaw_single,
    map_smul, backwardRaw_tmul, LinearMap.id_apply]
  have h := Coinvariants.mk_self_apply (k := ℚ) (G := G) (V := T H M N) (src H p q) g
    ((MonoidAlgebra.single ((1 : G) : G ⧸ H) 1 ⊗ₜ[ℚ] p g⁻¹ m) ⊗ₜ[ℚ] q g⁻¹ n)
  rw [← h]
  simp [src_single, ← map_smul, TensorProduct.smul_tmul', MonoidAlgebra.smul_single]

end OMA.Mo190833

theorem OMA.solution : type_of% @OMA.S_mo_190833.main := by
  intro G instG H M N instM modM instN modN p q
  exact ⟨LinearEquiv.ofLinearMap (OMA.Mo190833.forward H p q) (OMA.Mo190833.backward H p q)
    (OMA.Mo190833.forward_backward H p q) (OMA.Mo190833.backward_forward H p q)⟩