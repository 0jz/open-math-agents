import OMAStatements.S_mo_146314

open OMA.S_mo_146314 Filter
open scoped BigOperators Topology

namespace OMA
section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

abbrev Anti (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] := X →SL[starRingEnd ℂ] ℂ

noncomputable def csEvalDom (b : SchauderBasis ℂ X) (n : ℕ) : SumDomain X →L[ℂ] ℂ :=
  let e : Anti X →ₗ[ℂ] ℂ :=
    { toFun := fun f => f (b n), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  (b.coord n).comp (WithLp.fstL 1 ℂ X (Anti X)) +
    (e.mkContinuous ‖b n‖ (fun f => (f.le_opNorm _).trans_eq (mul_comm _ _))).comp
      (WithLp.sndL 1 ℂ X (Anti X))

lemma csEvalDom_apply (b : SchauderBasis ℂ X) (n : ℕ) (z : SumDomain X) :
    csEvalDom b n z = coordinateSum b z n := rfl

instance csClosed (b : SchauderBasis ℂ X) : IsClosed (↑(coordinateSum b).ker : Set (SumDomain X)) := by
  have h : (↑(coordinateSum b).ker : Set (SumDomain X)) = ⋂ n : ℕ, (csEvalDom b n) ⁻¹' {0} := by
    ext z
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, csEvalDom_apply]
    exact ⟨fun hz n => congrFun hz n, fun hz => funext hz⟩
  rw [h]
  exact isClosed_iInter (fun n => isClosed_singleton.preimage (csEvalDom b n).continuous)

noncomputable def csEval (b : SchauderBasis ℂ X) (n : ℕ) : CoordinateSumSpace b →L[ℂ] ℂ :=
  (coordinateSum b).ker.liftQL (csEvalDom b n) (by
    intro z hz
    change csEvalDom b n z = 0
    rw [csEvalDom_apply]
    exact congrFun (LinearMap.mem_ker.mp hz) n)

lemma csEval_apply (b : SchauderBasis ℂ X) (n : ℕ) (q : CoordinateSumSpace b) :
    csEval b n q = sumCoordinates b q n := by
  obtain ⟨z, rfl⟩ := (coordinateSum b).ker.mkQ_surjective q
  rfl

noncomputable def csLeft (b : SchauderBasis ℂ X) : X →ₗ[ℂ] CoordinateSumSpace b :=
  (coordinateSum b).ker.mkQ.comp ((WithLp.linearEquiv 1 ℂ (X × Anti X)).symm.toLinearMap.comp (LinearMap.inl ℂ X (Anti X)))

noncomputable def csRight (b : SchauderBasis ℂ X) : Anti X →ₗ[ℂ] CoordinateSumSpace b :=
  (coordinateSum b).ker.mkQ.comp ((WithLp.linearEquiv 1 ℂ (X × Anti X)).symm.toLinearMap.comp (LinearMap.inr ℂ X (Anti X)))

lemma csLeft_norm (b : SchauderBasis ℂ X) (x : X) : ‖csLeft b x‖ ≤ ‖x‖ := by
  refine (Submodule.Quotient.norm_mk_le (coordinateSum b).ker (WithLp.toLp 1 (x, 0))).trans_eq ?_
  simp

lemma csRight_norm (b : SchauderBasis ℂ X) (f : Anti X) : ‖csRight b f‖ ≤ ‖f‖ := by
  refine (Submodule.Quotient.norm_mk_le (coordinateSum b).ker (WithLp.toLp 1 (0, f))).trans_eq ?_
  simp

lemma csEval_left (b : SchauderBasis ℂ X) (n : ℕ) (x : X) : csEval b n (csLeft b x) = b.coord n x := by
  rw [csEval_apply]
  change b.coord n x + (0 : Anti X) (b n) = b.coord n x
  simp

lemma csEval_right (b : SchauderBasis ℂ X) (n : ℕ) (f : Anti X) : csEval b n (csRight b f) = f (b n) := by
  rw [csEval_apply]
  change b.coord n 0 + f (b n) = f (b n)
  simp

lemma csEval_inj (b : SchauderBasis ℂ X) {q r : CoordinateSumSpace b}
    (h : ∀ n, csEval b n q = csEval b n r) : q = r := by
  obtain ⟨x, rfl⟩ := (coordinateSum b).ker.mkQ_surjective q
  obtain ⟨y, rfl⟩ := (coordinateSum b).ker.mkQ_surjective r
  apply (Submodule.Quotient.eq ((coordinateSum b).ker)).mpr
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact funext fun n => h n

noncomputable def csPart (b : SchauderBasis ℂ X) (N : ℕ) (a : ℕ → ℂ) : CoordinateSumSpace b :=
  ∑ i ∈ Finset.range N, a i • csLeft b (b i)

lemma csEval_part (b : SchauderBasis ℂ X) (N : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    csEval b n (csPart b N a) = if n < N then a n else 0 := by
  classical
  simp only [csPart, map_sum, map_smul, csEval_left, b.ortho, Pi.single_apply, smul_eq_mul]
  simp [Finset.mem_range, mul_ite]

lemma csDual_sq (b : SchauderBasis ℂ X) (N : ℕ) (g : CoordinateSumSpace b →L[ℂ] ℂ)
    (hg : ∀ q, ‖g q‖ ≤ ‖q‖) : (∑ i ∈ Finset.range N, ‖g (csLeft b (b i))‖ ^ 2) ≤ ‖b.proj N‖ := by
  classical
  let l : ℕ → ℂ := fun i => g (csLeft b (b i))
  let F₀ : X →ₛₗ[starRingEnd ℂ] ℂ :=
    { toFun := fun x => (starRingEnd ℂ) (g (csLeft b (b.proj N x)))
      map_add' := by intro x y; simp only [map_add]
      map_smul' := by intro c x; simp only [map_smul, smul_eq_mul, map_mul] }
  have hb (x : X) : ‖F₀ x‖ ≤ ‖b.proj N‖ * ‖x‖ := by
    change ‖(starRingEnd ℂ) (g (csLeft b (b.proj N x)))‖ ≤ _
    rw [Complex.norm_conj]
    exact (hg _).trans ((csLeft_norm b _).trans ((b.proj N).le_opNorm x))
  let F : Anti X := F₀.mkContinuous ‖b.proj N‖ hb
  have hn : ‖F‖ ≤ ‖b.proj N‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) hb
  have he : csPart b N (fun i => (starRingEnd ℂ) (l i)) = csRight b F := by
    apply csEval_inj b
    intro n
    rw [csEval_part, csEval_right]
    change _ = (starRingEnd ℂ) (g (csLeft b (b.proj N (b n))))
    rw [b.proj_apply_basis_mem]
    split_ifs <;> simp [l]
  have hv : g (csRight b F) = (↑(∑ i ∈ Finset.range N, ‖l i‖ ^ 2) : ℂ) := by
    rw [← he]
    simp only [csPart, map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_pow]
    exact Finset.sum_congr rfl (fun i _ => Complex.conj_mul' (l i))
  have hh : ‖g (csRight b F)‖ ≤ ‖b.proj N‖ := (hg _).trans ((csRight_norm b F).trans hn)
  rw [hv, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hh
  exact hh

noncomputable abbrev LTwo := lp (fun _ : ℕ => ℂ) 2

lemma csPart_bound (b : SchauderBasis ℂ X) (M : ℝ) (hM : 0 ≤ M)
    (N : ℕ) (hN : ‖b.proj N‖ ≤ M) (a : LTwo) : ‖csPart b N a‖ ≤ Real.sqrt M * ‖a‖ := by
  classical
  let q := csPart b N a
  obtain ⟨g, hg, hq⟩ := exists_dual_vector'' ℂ q
  have hqnorm : ‖q‖ = ‖g q‖ := by simp [hq]
  have hcontract (r : CoordinateSumSpace b) : ‖g r‖ ≤ ‖r‖ :=
    (g.le_opNorm r).trans (by simpa using mul_le_mul_of_nonneg_right hg (norm_nonneg r))
  have hgs := (csDual_sq b N g hcontract).trans hN
  have ha : (∑ i ∈ Finset.range N, ‖a i‖ ^ 2) ≤ ‖a‖ ^ 2 := by
    simpa [Real.rpow_natCast] using
      (lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ENNReal).toReal) a (Finset.range N))
  have ht : ‖q‖ ≤ ∑ i ∈ Finset.range N, ‖a i‖ * ‖g (csLeft b (b i))‖ := by
    have he : g q = ∑ i ∈ Finset.range N, a i * g (csLeft b (b i)) := by
      simp only [q, csPart, map_sum, map_smul, smul_eq_mul]
    calc
      ‖q‖ = ‖g q‖ := hqnorm
      _ = ‖∑ i ∈ Finset.range N, a i * g (csLeft b (b i))‖ := congrArg norm he
      _ ≤ _ := by simpa only [norm_mul] using
        norm_sum_le (Finset.range N) (fun i => a i * g (csLeft b (b i)))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun i => ‖a i‖)
    (fun i => ‖g (csLeft b (b i))‖)
  have hs : ‖q‖ ^ 2 ≤ (Real.sqrt M * ‖a‖) ^ 2 := calc
    _ ≤ (∑ i ∈ Finset.range N, ‖a i‖ * ‖g (csLeft b (b i))‖) ^ 2 := by
      gcongr
    _ ≤ (∑ i ∈ Finset.range N, ‖a i‖ ^ 2) * ∑ i ∈ Finset.range N, ‖g (csLeft b (b i))‖ ^ 2 := hcs
    _ ≤ ‖a‖ ^ 2 * M := mul_le_mul ha hgs (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    _ = _ := by rw [mul_pow, Real.sq_sqrt hM, mul_comm]
  exact le_of_sq_le_sq hs (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

end

noncomputable def truncTwo (N : ℕ) (a : LTwo) : LTwo :=
  ∑ i ∈ Finset.range N, lp.single 2 i (a i)

lemma truncTwo_apply (N : ℕ) (a : LTwo) (n : ℕ) : truncTwo N a n = if n < N then a n else 0 := by
  classical
  simp only [truncTwo, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single]
  simp [Finset.mem_range]

lemma truncTwo_tendsto (a : LTwo) : Tendsto (fun N => truncTwo N a) atTop (𝓝 a) := by
  exact (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) a).tendsto_sum_nat

noncomputable def finiteTwo : Submodule ℂ LTwo where
  carrier := {a | ∃ N : ℕ, ∀ i ≥ N, a i = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, fun i hi => by
      change a i + b i = 0
      rw [hm i (le_max_left _ _ |>.trans hi), hn i (le_max_right _ _ |>.trans hi), add_zero]⟩
  smul_mem' := by
    rintro c a ⟨N, hN⟩
    exact ⟨N, fun i hi => by change c • a i = 0; rw [hN i hi, smul_zero]⟩

lemma denseFiniteTwo : DenseRange finiteTwo.subtype := by
  intro a
  apply mem_closure_of_tendsto (truncTwo_tendsto a)
  exact Eventually.of_forall fun N => ⟨⟨truncTwo N a, N, fun i hi => by
    simp [truncTwo_apply, not_lt.mpr hi]⟩, rfl⟩

lemma csExtend {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (f : finiteTwo →ₗ[ℂ] Y) (C : ℝ) (hf : ∀ v, ‖f v‖ ≤ C * ‖finiteTwo.subtype v‖) :
    ∃ G : LTwo →L[ℂ] Y, ∀ v, G (finiteTwo.subtype v) = f v := by
  refine ⟨f.extendOfNorm finiteTwo.subtype, ?_⟩
  exact LinearMap.extendOfNorm_eq (f := f) (e := finiteTwo.subtype) denseFiniteTwo ⟨C, hf⟩

end OMA

open OMA

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_146314.main := by
  classical
  intro X _ _ _ b
  obtain ⟨M, hM⟩ := b.exists_norm_proj_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  choose N hN using (fun a : finiteTwo => show ∃ N : ℕ, ∀ i ≥ N, (a : LTwo) i = 0 from a.property)
  let f₀ (a : finiteTwo) := csPart b (N a) (a : LTwo)
  have he (a : finiteTwo) (n : ℕ) : csEval b n (f₀ a) = (a : LTwo) n := by
    change csEval b n (csPart b (N a) (a : LTwo)) = _
    rw [csEval_part]
    split_ifs with hi
    · rfl
    · exact (hN a n (Nat.le_of_not_gt hi)).symm
  let f : finiteTwo →ₗ[ℂ] CoordinateSumSpace b :=
    { toFun := f₀
      map_add' := by
        intro a c
        apply csEval_inj b
        intro n
        rw [map_add, he, he, he]
        rfl
      map_smul' := by
        intro c a
        apply csEval_inj b
        intro n
        rw [map_smul, he, he]
        rfl }
  have hf (a : finiteTwo) : ‖f a‖ ≤ Real.sqrt M * ‖finiteTwo.subtype a‖ :=
    csPart_bound b M hM0 (N a) (hM (N a)) (a : LTwo)
  obtain ⟨ι, hι⟩ := csExtend (Y := CoordinateSumSpace b) f (Real.sqrt M) hf
  refine ⟨ι, fun a n => ?_⟩
  rw [← csEval_apply]
  have hc : Continuous (fun a : LTwo => a n) := (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n).continuous
  have hext : (fun a => csEval b n (ι a)) = (fun a : LTwo => a n) := by
    apply denseFiniteTwo.equalizer ((csEval b n).continuous.comp ι.continuous) hc
    funext v
    change csEval b n (ι (finiteTwo.subtype v)) = (v : LTwo) n
    rw [hι]
    exact he v n
  exact congrFun hext a
