import OMAStatements.S_mo_173667
import Mathlib

open OMA.S_mo_173667
open scoped TensorProduct

private lemma trace_eq_add_quotient {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (W : Submodule K V) (f : V →ₗ[K] V)
    (hW : ∀ w ∈ W, f w ∈ W) :
    LinearMap.trace K V f =
      LinearMap.trace K W (f.restrict hW) +
      LinearMap.trace K (V ⧸ W) (W.mapQ W f (fun w hw => hW w hw)) := by
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
  let e : (W × U) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl W U hU
  let eQ : U ≃ₗ[K] (V ⧸ W) := (Submodule.quotientEquivOfIsCompl W U hU).symm
  let bW := Module.finBasis K W
  let bU := Module.finBasis K U
  let bV : Module.Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K U)) K V :=
    (bW.prod bU).map e
  let bQ : Module.Basis (Fin (Module.finrank K U)) K (V ⧸ W) := bU.map eQ
  rw [LinearMap.trace_eq_matrix_trace K bV,
      LinearMap.trace_eq_matrix_trace K bW,
      LinearMap.trace_eq_matrix_trace K bQ]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    have hbv : bV (Sum.inl i) = (bW i : V) := by
      simp [bV, e]
    have hmap : f (bV (Sum.inl i)) = e (f.restrict hW (bW i), 0) := by
      rw [hbv]
      simp [e, LinearMap.restrict_apply]
    rw [hmap]
    simp [bV]
  · apply Finset.sum_congr rfl
    intro j _
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    have hbv : bV (Sum.inr j) = (bU j : V) := by
      simp [bV, e]
    have heQ_apply : ∀ u : U, eQ u = Submodule.Quotient.mk (u : V) := fun u => rfl
    have hbq : bQ j = Submodule.Quotient.mk (bU j : V) := heQ_apply (bU j)
    set p : W × U := e.symm (f (bU j : V))
    have hfp : f (bU j : V) = (p.1 : V) + (p.2 : V) := by
      have := e.apply_symm_apply (f (bU j : V))
      simpa [e, p] using this.symm
    have hq_eq : (W.mapQ W f (fun w hw => hW w hw)) (bQ j) = eQ p.2 := by
      rw [hbq, Submodule.mapQ_apply, hfp, Submodule.Quotient.mk_add,
          (Submodule.Quotient.mk_eq_zero W).mpr p.1.2, zero_add, heQ_apply]
    have h1 : bV.repr (f (bV (Sum.inr j))) (Sum.inr j) = bU.repr p.2 j := by
      rw [hbv]
      have : bV.repr (f (bU j : V)) = (bW.prod bU).repr p := by
        simp [bV, p]
      rw [this]
      simp
    have h2 : bQ.repr ((W.mapQ W f (fun w hw => hW w hw)) (bQ j)) j = bU.repr p.2 j := by
      rw [hq_eq]
      simp [bQ]
    rw [h1, h2]

private lemma trace_ad_lie_comp_eq_zero_of_isAlgClosed
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (L : Type) [LieRing L] [LieAlgebra K L] [LieAlgebra.IsSolvable L] :
    ∀ (d : ℕ) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [LieRingModule L V] [LieModule K L V],
      Module.finrank K V = d →
      ∀ x y z : L,
        LinearMap.trace K V ((LieModule.toEnd K L V ⁅x, y⁆).comp (LieModule.toEnd K L V z)) = 0 := by
  intro d
  induction d with
  | zero =>
    intro V _ _ _ _ _ hd x y z
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd
    have hbot : (LieModule.toEnd K L V ⁅x, y⁆).comp (LieModule.toEnd K L V z) = 0 :=
      Subsingleton.elim _ _
    rw [hbot, map_zero]
  | succ d ih =>
    intro V _ _ _ _ _ hd x y z
    have hpos : 0 < Module.finrank K V := by omega
    have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K L V
    obtain ⟨⟨v, hv_mem⟩, hv_ne⟩ := exists_ne (0 : LieModule.weightSpace V χ)
    have hv0 : v ≠ 0 := fun h => hv_ne (Subtype.ext h)
    have hv_act : ∀ u : L, ⁅u, v⁆ = χ u • v := by
      rw [LieModule.mem_weightSpace] at hv_mem
      exact hv_mem
    let W : LieSubmodule K L V :=
      { toSubmodule := K ∙ v
        lie_mem := fun {u w} hw => by
          rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
          rw [lie_smul, hv_act u, smul_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v)) }
    let f : V →ₗ[K] V := (LieModule.toEnd K L V ⁅x, y⁆).comp (LieModule.toEnd K L V z)
    have hW : ∀ w ∈ (W : Submodule K V), f w ∈ (W : Submodule K V) := fun w hw => by
      change ⁅⁅x, y⁆, ⁅z, w⁆⁆ ∈ W
      exact W.lie_mem (W.lie_mem hw)
    rw [trace_eq_add_quotient (W : Submodule K V) f hW]
    have hfW : f.restrict hW = 0 := by
      apply LinearMap.ext
      rintro ⟨w, hw⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      apply Subtype.ext
      change ⁅⁅x, y⁆, ⁅z, c • v⁆⁆ = 0
      rw [lie_smul, hv_act z, smul_smul, lie_smul, lie_lie, hv_act y, hv_act x,
          lie_smul, lie_smul, hv_act x, hv_act y, smul_smul, smul_smul, mul_comm (χ x) (χ y),
          sub_self, smul_zero]
    have htr1 : LinearMap.trace K (W : Submodule K V) (f.restrict hW) = 0 := by
      rw [hfW, map_zero]
    have hfinW : Module.finrank K (W : Submodule K V) = 1 :=
      finrank_span_singleton hv0
    have hfinQ : Module.finrank K (V ⧸ W) = d := by
      have hadd := Submodule.finrank_quotient_add_finrank (W : Submodule K V)
      change Module.finrank K (V ⧸ (W : Submodule K V)) = d
      omega
    have hmapQ : (W : Submodule K V).mapQ (W : Submodule K V) f (fun w hw => hW w hw) =
        (LieModule.toEnd K L (V ⧸ W) ⁅x, y⁆).comp (LieModule.toEnd K L (V ⧸ W) z) := by
      apply Submodule.linearMap_qext
      ext u
      rfl
    have htr2 : LinearMap.trace K (V ⧸ W)
        ((W : Submodule K V).mapQ (W : Submodule K V) f (fun w hw => hW w hw)) = 0 := by
      rw [hmapQ]
      exact ih (V ⧸ W) hfinQ x y z
    rw [htr1, zero_add]
    exact htr2

private lemma g_eq_killingForm {K L ι : Type} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [Fintype ι] (T : Module.Basis ι K L) (j m : ι) :
    g T j m = killingForm K L (T j) (T m) := by
  classical
  have hsymm : killingForm K L (T j) (T m) = killingForm K L (T m) (T j) :=
    (LieModule.traceForm_isSymm K L L).eq (T j) (T m)
  rw [hsymm, killingForm, LieModule.traceForm_apply_apply, LinearMap.trace_eq_matrix_trace K T]
  simp only [g, Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    LieModule.toEnd_apply_apply]
  apply Finset.sum_congr rfl
  intro i _
  have h1 : ⁅T j, T i⁆ = -∑ k : ι, C T i j k • T k := by
    rw [← lie_skew (T j) (T i)]
    congr 1
    exact (T.sum_repr ⁅T i, T j⁆).symm
  rw [h1, lie_neg, lie_sum, map_neg, map_sum]
  simp only [lie_smul, map_smul, Finsupp.coe_neg, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have h2 : ⁅T m, T k⁆ = -⁅T k, T m⁆ := (lie_skew (T m) (T k)).symm
  rw [h2, map_neg, Finsupp.coe_neg, Pi.neg_apply]
  simp only [C]
  ring

private lemma S_eq_killingForm {K L ι : Type} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [Fintype ι] (T : Module.Basis ι K L) (i j m : ι) :
    S T i j m = killingForm K L ⁅T i, T j⁆ (T m) := by
  unfold S
  simp_rw [g_eq_killingForm]
  have hrep : ⁅T i, T j⁆ = ∑ k : ι, C T i j k • T k := (T.sum_repr ⁅T i, T j⁆).symm
  conv_rhs => rw [hrep]
  simp [map_sum, map_smul, smul_eq_mul]

private lemma S_zero_iff_killingForm {K L ι : Type} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [Fintype ι] (T : Module.Basis ι K L) :
    (∀ i j m : ι, S T i j m = 0) ↔ ∀ x y z : L, killingForm K L ⁅x, y⁆ z = 0 := by
  simp_rw [S_eq_killingForm]
  constructor
  · intro h x y z
    rw [← T.sum_repr x, ← T.sum_repr y, ← T.sum_repr z]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, h, mul_zero,
      Finset.sum_const_zero]
  · intro h i j m
    exact h (T i) (T j) (T m)

private lemma killingForm_baseChange
    {K K' L ι : Type} [Field K] [Field K'] [Algebra K K']
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [Fintype ι]
    (T : Module.Basis ι K L) (x y z : L) :
    algebraMap K K' (killingForm K L ⁅x, y⁆ z) =
      killingForm K' (K' ⊗[K] L) ⁅(1 : K') ⊗ₜ[K] x, (1 : K') ⊗ₜ[K] y⁆ ((1 : K') ⊗ₜ[K] z) := by
  classical
  have hcomm : ⁅(1 : K') ⊗ₜ[K] x, (1 : K') ⊗ₜ[K] y⁆ = (1 : K') ⊗ₜ[K] ⁅x, y⁆ := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
  rw [hcomm, killingForm, killingForm, LieModule.traceForm_apply_apply,
      LieModule.traceForm_apply_apply,
      LinearMap.trace_eq_matrix_trace K T,
      LinearMap.trace_eq_matrix_trace K' (T.baseChange K')]
  simp only [Matrix.trace, Matrix.diag, map_sum, LinearMap.toMatrix_apply,
    LinearMap.comp_apply, LieModule.toEnd_apply_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.Basis.baseChange_apply K' T i]
  have hact : ⁅(1 : K') ⊗ₜ[K] ⁅x, y⁆, ⁅(1 : K') ⊗ₜ[K] z, (1 : K') ⊗ₜ[K] T i⁆⁆ =
      (1 : K') ⊗ₜ[K] ⁅⁅x, y⁆, ⁅z, T i⁆⁆ := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one,
        LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
  rw [hact, Module.Basis.baseChange_repr_tmul K' T 1 ⁅⁅x, y⁆, ⁅z, T i⁆⁆ i]
  simp [Algebra.smul_def]

theorem OMA.solution : type_of% @OMA.S_mo_173667.main := by
  intro K _ _ L _ _ _ _ ι _ T
  classical
  rw [S_zero_iff_killingForm T]
  constructor
  · intro h
    apply LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero (R := K) (L := L)
    intro x y hy
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero] at hy
    have hy' : y ∈ Submodule.span K { ⁅a, b⁆ | (a ∈ (⊤ : LieIdeal K L)) (b ∈ (⊤ : LieIdeal K L)) } := by
      rw [← LieSubmodule.lieIdeal_oper_eq_linear_span']
      exact hy
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
      (fun c a _ ha => by simp [ha]) hy'
    rintro _ ⟨a, _, b, _, rfl⟩
    rw [show killingForm K L x ⁅a, b⁆ = killingForm K L ⁅a, b⁆ x from
      (LieModule.traceForm_isSymm K L L).eq x ⁅a, b⁆]
    exact h a b x
  · intro hsolv x y z
    let Kbar := AlgebraicClosure K
    let Lbar := Kbar ⊗[K] L
    have hsolv_bar : LieAlgebra.IsSolvable Lbar := inferInstance
    have h0 : killingForm Kbar Lbar ⁅(1 : Kbar) ⊗ₜ[K] x, (1 : Kbar) ⊗ₜ[K] y⁆
        ((1 : Kbar) ⊗ₜ[K] z) = 0 :=
      trace_ad_lie_comp_eq_zero_of_isAlgClosed Kbar Lbar (Module.finrank Kbar Lbar) Lbar rfl
        ((1 : Kbar) ⊗ₜ[K] x) ((1 : Kbar) ⊗ₜ[K] y) ((1 : Kbar) ⊗ₜ[K] z)
    have hbc := killingForm_baseChange (K' := Kbar) T x y z
    apply (algebraMap K Kbar).injective
    rw [map_zero, hbc, h0]
