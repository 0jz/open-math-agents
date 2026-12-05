import OMAStatements.S_mo_424864

namespace OMA.TensorMax
open OMA.S_mo_424864 Matrix
open scoped BigOperators
variable {n m : ℕ}

lemma sq_col (A : Unitary n) (j : Fin n) : ∑ i, Complex.normSq (A.val i j) = 1 := by
  have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => B j j) (Matrix.mem_unitaryGroup_iff'.mp A.property)
  have H : ∑ i, A.val i j * star (A.val i j) = 1 := by simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using h
  simp only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum] at H
  exact_mod_cast H

lemma root_mem {z : ℂ} (hz : z ≠ 0) : Units.mk0 z hz ∈ rootsOfUnity m ℂ ↔ z ^ m = 1 := by
  rw [mem_rootsOfUnity]
  exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

noncomputable def dg (i : Fin n) (z : ℂ) (hz : z * star z = 1) : Unitary n := by
  classical
  refine ⟨diagonal (fun j => if j = i then z else 1), Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  change diagonal _ * (diagonal _)ᴴ = 1
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst b
    have hz' : z * (starRingEnd ℂ) z = 1 := hz
    by_cases ha : a = i <;> simp [ha, hz']
  · simp [hab]

lemma dg_mem (i : Fin n) {z : ℂ} (hz : z * star z = 1) (h : z ^ m = 1) : dg i z hz ∈ M m n := by
  classical
  have h0 : z ≠ 0 := by intro hh; simp [hh] at hz
  have hd : ∀ a b : Fin n, (dg i z hz).val a b ≠ 0 ↔ a = b := by
    intro a b
    by_cases hab : a = b
    · subst b; by_cases hai : a = i <;> simp [dg, h0, hai]
    · simp [dg, hab]
  refine ⟨⟨fun a => ⟨a, (hd a a).2 rfl, fun b hb => ((hd a b).1 hb).symm⟩,
    fun b => ⟨b, (hd b b).2 rfl, fun a ha => (hd a b).1 ha⟩⟩, ?_⟩
  intro a b hab
  have := (hd a b).1 hab
  subst b
  apply (root_mem hab).2
  simp only [dg, Matrix.diagonal_apply_eq]
  split_ifs <;> simp [h]

noncomputable def pu (s : Equiv.Perm (Fin n)) : Unitary n := by
  refine ⟨s.permMatrix ℂ, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  change s.permMatrix ℂ * (s.permMatrix ℂ)ᴴ = 1
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  simp

lemma pu_mem (s : Equiv.Perm (Fin n)) : pu s ∈ M m n := by
  have h : ∀ a b : Fin n, (pu s).val a b ≠ 0 ↔ s a = b := by
    intro a b
    by_cases hh : s a = b <;> simp [pu, Equiv.Perm.permMatrix, hh]
  refine ⟨⟨fun a => ⟨s a, (h a (s a)).mpr rfl, fun b hb => ((h a b).mp hb).symm⟩,
    fun b => ⟨s.symm b, (h _ _).mpr (s.apply_symm_apply b), fun a ha => s.injective ((h _ _).mp ha |>.trans (s.apply_symm_apply b).symm)⟩⟩, ?_⟩
  intro a b hab
  have hh := (h _ _).mp hab
  apply (root_mem hab).2
  simp [pu, Equiv.Perm.permMatrix, hh]

lemma pu_mul_apply (s : Equiv.Perm (Fin n)) (A : Unitary n) (i j : Fin n) :
    (pu s * A).val i j = A.val (s i) j := by
  change (s.permMatrix ℂ * A.val) i j = _
  simp [Matrix.mul_apply, Equiv.Perm.permMatrix]

lemma mul_pu_apply (s : Equiv.Perm (Fin n)) (A : Unitary n) (i j : Fin n) :
    (A * pu s).val i j = A.val i (s.symm j) := by
  change (A.val * s.permMatrix ℂ) i j = _
  simp [Matrix.mul_apply, Equiv.Perm.permMatrix, ← Equiv.eq_symm_apply, mul_ite]

lemma trace_diag_diff (A : Unitary n) (i : Fin n) {z : ℂ} (hz : z * star z = 1) :
    (dg i z hz * A).val.trace - A.val.trace = (z - 1) * A.val i i := by
  simp only [Matrix.UnitaryGroup.mul_val, dg, diagonal_mul, Matrix.trace, diag_apply, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro j _ h; simp [h]
  · simp

lemma conj_dg (A : Unitary n) (i : Fin n) {z : ℂ} (hz : z * star z = 1) (a b : Fin n) :
    (A * dg i z hz * A⁻¹).val a b = (1 : Matrix (Fin n) (Fin n) ℂ) a b + (z - 1) * (A.val a i * star (A.val b i)) := by
  have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => B a b) (Matrix.mem_unitaryGroup_iff.mp A.property)
  change (A.val * diagonal (fun j => if j = i then z else 1) * star A.val) a b = _
  rw [← h, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply]
  have H : ∑ j, A.val a j * (if j = i then z else 1) * star (A.val b j) - ∑ j, A.val a j * star (A.val b j) =
      (z - 1) * (A.val a i * star (A.val b i)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp; ring
    · intro j _ h; simp [h]
    · simp
  exact (sub_eq_iff_eq_add.mp H).trans (add_comm _ _)

lemma trace_swap_diff (B : Unitary n) {a b : Fin n} (hab : a ≠ b) :
    (pu (Equiv.swap a b) * B).val.trace - B.val.trace =
    (B.val b a - B.val a a) + (B.val a b - B.val b b) := by
  simp only [Matrix.trace, diag_apply, pu_mul_apply, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset (Finset.subset_univ {a,b}) (fun i _ hi => ?_)]
  · simp [hab]; ring
  · have Ha : i ≠ a := fun h => hi (by simp [h])
    have Hb : i ≠ b := fun h => hi (by simp [h])
    rw [Equiv.swap_apply_of_ne_of_ne Ha Hb, sub_self]

lemma finite_pow (G : Subgroup (Unitary n)) [Fintype G] {A : Unitary n} (h : A ∈ G) : A.val ^ Fintype.card G = 1 := by
  have hg : (⟨A, h⟩ : G) ^ Fintype.card G = 1 := pow_card_eq_one
  exact congrArg (fun a : G => a.val.val) hg

lemma norm_root {z : ℂ} {r : ℕ} (hr : r ≠ 0) (h : z ^ r = 1) : ‖z‖ = 1 := by
  have H : ‖z‖ ^ r = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hr).mp (H.trans (one_pow r).symm)

lemma root_star {z : ℂ} {r : ℕ} (hr : r ≠ 0) (h : z ^ r = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, norm_root hr h, one_pow]
  rfl

lemma root_int {R : Type} [CommRing R] [Algebra R ℂ] {z : ℂ} {r : ℕ} (hr : r ≠ 0) (h : z ^ r = 1) : IsIntegral R z := by
  refine ⟨Polynomial.X ^ r - 1, Polynomial.monic_X_pow_sub_C _ hr, ?_⟩
  simp [h]

lemma root_in_field {r : ℕ} [NeZero r] {w z : ℂ} (hw : IsPrimitiveRoot w r) (hz : z ^ r = 1) :
    z ∈ IntermediateField.adjoin ℚ ({w} : Set ℂ) := by
  obtain ⟨k, -, hk⟩ := hw.eq_pow_of_pow_eq_one hz
  rw [← hk]
  exact (IntermediateField.adjoin ℚ ({w} : Set ℂ)).pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) k

lemma trace_info {r : ℕ} {w : ℂ} [NeZero r] (hw : IsPrimitiveRoot w r)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A ^ r = 1) :
    A.trace ∈ IntermediateField.adjoin ℚ ({w} : Set ℂ) ∧ IsIntegral ℤ A.trace := by
  classical
  let K := IntermediateField.adjoin ℚ ({w} : Set ℂ)
  have hz (z : ℂ) (hz : z ∈ A.charpoly.roots) : z ^ r = 1 := by
    have he : A.charpoly.IsRoot z := (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hz
    have H := (Module.End.hasEigenvalue_iff_isRoot_charpoly (Matrix.toLin' A) z).mpr (by rwa [Matrix.charpoly_toLin'])
    obtain ⟨v, hv, hv0⟩ := H.exists_hasEigenvector
    have hB : (Matrix.toLin' A) ^ r = 1 := by
      change Matrix.toLinAlgEquiv' A ^ r = 1
      simpa only [map_pow, map_one] using congrArg (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _) hA
    have hs := Module.End.mem_eigenspace_iff.mp hv
    have hx : ((Matrix.toLin' A) ^ r) v = z ^ r • v := by
      simpa using (Module.End.aeval_apply_of_mem_apply_eq_smul (p := (Polynomial.X : Polynomial ℂ) ^ r) hs)
    rw [hB] at hx
    change v = z ^ r • v at hx
    exact (smul_left_injective ℂ hv0) (hx.symm.trans (one_smul ℂ v).symm)
  have hind (s : Multiset ℂ) (hs : ∀ z ∈ s, z ^ r = 1) : s.sum ∈ K ∧ IsIntegral ℤ s.sum := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨K.zero_mem, isIntegral_zero⟩
    | @cons a s ih =>
      have ha := hs a (Multiset.mem_cons_self _ _)
      have ih' := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
      rw [Multiset.sum_cons]
      exact ⟨K.add_mem (root_in_field hw ha) ih'.1, (root_int (NeZero.ne r) ha).add ih'.2⟩
  rw [Matrix.trace_eq_sum_roots_charpoly]
  exact hind _ hz

lemma map_aeval_hom {K : IntermediateField ℚ ℂ} (σ : K →ₐ[ℚ] ℂ) (a : K) (P : Polynomial ℚ) :
    σ (Polynomial.aeval a P) = Polynomial.aeval (σ a) P := by
  exact (DFunLike.congr_fun (Polynomial.aeval_algHom σ a) P).symm

noncomputable def conjRat : ℂ →ₐ[ℚ] ℂ where
  toRingHom := starRingEnd ℂ
  commutes' q := by simp

lemma star_lift {r : ℕ} [NeZero r] {w : ℂ} (hw : IsPrimitiveRoot w r)
    (a : IntermediateField.adjoin ℚ ({w} : Set ℂ)) :
    ∃ b : IntermediateField.adjoin ℚ ({w} : Set ℂ), (b : ℂ) = star (a : ℂ) ∧
      ∀ σ : (IntermediateField.adjoin ℚ ({w} : Set ℂ)) →ₐ[ℚ] ℂ, σ b = star (σ a) := by
  classical
  let K := IntermediateField.adjoin ℚ ({w} : Set ℂ)
  let W : K := ⟨w, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have hW : W ^ r = 1 := Subtype.ext hw.pow_eq_one
  have hh (σ : K →ₐ[ℚ] ℂ) : star (σ W) = σ (W⁻¹) := by
    have hpow : σ W ^ r = 1 := by rw [← map_pow, hW, map_one]
    have h := root_star (NeZero.ne r) hpow
    have hne : σ W ≠ 0 := fun hz => by simp [hz, NeZero.ne r] at hpow
    rw [map_inv₀, ← mul_right_inj' hne, mul_inv_cancel₀ hne]
    exact h
  obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ (a : ℂ)).mp a.property
  have H : a = Polynomial.aeval W P / Polynomial.aeval W Q := by
    apply Subtype.ext
    have HH (σ : K →ₐ[ℚ] ℂ) : σ (Polynomial.aeval W P / Polynomial.aeval W Q) =
        Polynomial.aeval (σ W) P / Polynomial.aeval (σ W) Q := by rw [map_div₀, map_aeval_hom, map_aeval_hom]
    exact hPQ.trans (HH K.val).symm
  let b : K := Polynomial.aeval W⁻¹ P / Polynomial.aeval W⁻¹ Q
  have hmap (σ : K →ₐ[ℚ] ℂ) : σ b = star (σ a) := by
    change σ (_ / _) = conjRat (σ a)
    rw [H, map_div₀, map_div₀, map_aeval_hom, map_aeval_hom, map_aeval_hom, map_aeval_hom, ← hh σ, map_div₀]
    congr 1 <;> exact (DFunLike.congr_fun (Polynomial.aeval_algHom conjRat (σ W)) _)
  exact ⟨b, hmap K.val, hmap⟩

lemma geom_norm {z : ℂ} {m : ℕ} (h : IsPrimitiveRoot z m) (hm : 1 < m) :
    ∑ k ∈ (Finset.range m).erase 0, Complex.normSq (z ^ k - 1) = 2 * (m : ℝ) := by
  classical
  have H k : Complex.normSq (z ^ k) = 1 := by
    have hp : (z ^ k) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
    rw [← Complex.sq_norm, norm_root (by omega) hp, one_pow]
  rw [Finset.sum_erase_eq_sub (Finset.mem_range.mpr (by omega))]
  simp only [pow_zero, sub_self, map_zero, sub_zero]
  simp only [Complex.normSq_sub, H, map_one, mul_one, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Complex.re_sum, h.geom_sum_eq_zero hm, Complex.zero_re, mul_zero, sub_zero,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

section
variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

lemma emb_sum_lb (hne : Nonempty (K →ₐ[ℚ] ℂ)) {x : K} (hx : IsIntegral ℤ x)
    (f : (K →ₐ[ℚ] ℂ) → ℝ) (hf : ∀ σ, 0 < f σ) {e : ℕ} (he : e ≠ 0)
    (hxσ : ∀ σ : K →ₐ[ℚ] ℂ, (σ x).im = 0 ∧ 0 < (σ x).re ∧ (σ x).re ≤ f σ ^ e) :
    (Fintype.card (K →ₐ[ℚ] ℂ) : ℝ) ≤ ∑ σ, f σ := by
  classical
  let _ := hne
  let g (σ : K →ₐ[ℚ] ℂ) := (σ x).re
  have hp : 0 < ∏ σ, g σ := Finset.prod_pos fun σ _ => (hxσ σ).2.1
  have hc : ((Algebra.norm ℚ x : ℚ) : ℝ) = ∏ σ, g σ := by
    have hc := Algebra.norm_eq_prod_embeddings ℚ ℂ x
    have hmap (σ : K →ₐ[ℚ] ℂ) : σ x = ((g σ : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [g, (hxσ σ).1]
    simp_rw [hmap, ← Complex.ofReal_prod] at hc
    exact congrArg Complex.re hc
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx))
  change (z : ℚ) = _ at hz
  have hz' : (z : ℝ) = ∏ σ, g σ := by rw [← hc, ← hz]; norm_cast
  have hz0 : 0 < z := by exact_mod_cast (hz' ▸ hp : 0 < (z : ℝ))
  have hprod : 1 ≤ ∏ σ, g σ := by
    rw [← hz']; exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  have hfg : (∏ σ, g σ) ≤ (∏ σ, f σ) ^ e := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod (fun σ _ => (hxσ σ).2.1.le) (fun σ _ => (hxσ σ).2.2)
  have hfprod : 1 ≤ ∏ σ, f σ := by
    by_contra! hh
    exact (not_lt_of_ge (hprod.trans hfg)) (pow_lt_one₀ (Finset.prod_nonneg fun σ _ => (hf σ).le) hh he)
  have hd : 0 < (Fintype.card (K →ₐ[ℚ] ℂ) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hagg := Real.geom_mean_le_arith_mean (Finset.univ : Finset (K →ₐ[ℚ] ℂ)) (fun _ => 1) f
    (fun _ _ => zero_le_one) (by simpa using hd) (fun σ _ => (hf σ).le)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hagg
  have hpow : 1 ≤ (∏ σ, f σ) ^ (Fintype.card (K →ₐ[ℚ] ℂ) : ℝ)⁻¹ :=
    Real.one_le_rpow hfprod (by positivity)
  simpa only [one_mul] using (le_div_iff₀ hd).mp (hpow.trans hagg)

lemma block_count {ι κ : Type} [Fintype κ] (s : Finset ι) (v : ι → κ → ℝ)
    (hn : Nonempty κ) (c : ℝ) (h1 : ∀ i ∈ s, (Fintype.card κ : ℝ) ≤ ∑ σ, v i σ)
    (h2 : ∀ σ, ∑ i ∈ s, v i σ = c) : (s.card : ℝ) ≤ c := by
  classical
  let _ := hn
  have h := Finset.sum_le_sum (fun i hi => h1 i hi)
  rw [Finset.sum_comm] at h
  simp only [Finset.sum_const, nsmul_eq_mul, h2, Finset.card_univ] at h
  rw [mul_comm (Fintype.card κ : ℝ) c] at h
  exact le_of_mul_le_mul_right h (by exact_mod_cast Fintype.card_pos)

lemma bound_weak (hm : 1 < m) (hK : Nonempty (K →ₐ[ℚ] ℂ))
    (z : K) (hz : IsPrimitiveRoot z m) (u : Fin n → K) (s : Finset (Fin n))
    (hs : ∀ i, i ∈ s ↔ u i ≠ 0)
    (hsum : ∀ σ : K →ₐ[ℚ] ℂ, ∑ i, Complex.normSq (σ (u i)) = 1)
    (hint : ∀ i k, k ∈ (Finset.range m).erase 0 → ∃ y : K, IsIntegral ℤ y ∧
      ∀ σ : K →ₐ[ℚ] ℂ, σ y = (Complex.normSq (σ z ^ k - 1) * Complex.normSq (σ (u i)) : ℝ)) :
    s.card * (m - 1) ≤ 2 * m := by
  classical
  let t := (Finset.range m).erase 0
  let v (ik : Fin n × ℕ) (σ : K →ₐ[ℚ] ℂ) : ℝ := Complex.normSq (σ z ^ ik.2 - 1) * Complex.normSq (σ (u ik.1))
  have HH : ((s ×ˢ t).card : ℝ) ≤ 2 * m := by
    apply block_count (s ×ˢ t) v hK (2 * m)
    · rintro ⟨i,k⟩ hik
      obtain ⟨hi,hk⟩ := Finset.mem_product.mp hik
      obtain ⟨hy, hI, hspec⟩ := hint i k hk
      have hp (σ : K →ₐ[ℚ] ℂ) : 0 < v (i,k) σ := by
        apply mul_pos
        · apply Complex.normSq_pos.mpr
          obtain ⟨h0, hlt⟩ := Finset.mem_erase.mp hk
          exact sub_ne_zero.mpr ((hz.map_of_injective σ.injective).pow_ne_one_of_pos_of_lt h0 (Finset.mem_range.mp hlt))
        · exact Complex.normSq_pos.mpr ((map_ne_zero σ).mpr ((hs _).mp hi))
      apply emb_sum_lb hK hI (v (i,k)) hp (e := 1) (by decide)
      intro σ
      rw [hspec σ, pow_one]
      exact ⟨rfl, hp σ, le_rfl⟩
    · intro σ
      have H : ∑ i ∈ s, Complex.normSq (σ (u i)) = 1 := by
        rw [← hsum σ]
        exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
          have H : u i = 0 := by by_contra! h; exact hi ((hs _).mpr h)
          simp [H])
      simp only [v, Finset.sum_product, ← Finset.sum_mul, ← Finset.mul_sum, H, mul_one]
      exact geom_norm (hz.map_of_injective σ.injective) hm
  rw [Finset.card_product] at HH
  have ht : t.card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  rw [ht] at HH
  exact_mod_cast HH

lemma bound_strong (hK : Nonempty (K →ₐ[ℚ] ℂ))
    (u : Fin n → K) (s : Finset (Fin n)) (hs : ∀ i, i ∈ s ↔ u i ≠ 0)
    (hsum : ∀ σ : K →ₐ[ℚ] ℂ, ∑ i, Complex.normSq (σ (u i)) = 1)
    (hint : ∀ i ∈ s, ∃ y : K, IsIntegral ℤ y ∧
      ∀ σ : K →ₐ[ℚ] ℂ, (σ y).im = 0 ∧ 0 < (σ y).re ∧ (σ y).re ≤ (2 * Complex.normSq (σ (u i))) ^ 2) :
    s.card ≤ 2 := by
  have HH : (s.card : ℝ) ≤ 2 := by
    apply block_count s (fun i σ => 2 * Complex.normSq (σ (u i))) hK
    · intro i hi
      obtain ⟨y, hy, hσ⟩ := hint i hi
      apply emb_sum_lb hK hy _ (fun σ => mul_pos (by norm_num) (Complex.normSq_pos.mpr ((map_ne_zero σ).mpr ((hs _).mp hi)))) (e := 2) (by decide) hσ
    · intro σ
      rw [← Finset.mul_sum]
      have H : ∑ i ∈ s, Complex.normSq (σ (u i)) = 1 := by
        rw [← hsum σ]
        exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
          have H : u i = 0 := by by_contra! h; exact hi ((hs _).mpr h)
          simp [H])
      rw [H, mul_one]
  exact_mod_cast HH

end

noncomputable def cs (A : Unitary n) (j : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => A.val i j ≠ 0)

@[simp] lemma mem_cs {A : Unitary n} {i j : Fin n} : i ∈ cs A j ↔ A.val i j ≠ 0 := by
  classical
  simp [cs]

lemma integral_lift (K : IntermediateField ℚ ℂ) (a : K) (h : IsIntegral ℤ (a : ℂ)) : IsIntegral ℤ a :=
  (isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective).mp h

lemma square_lift {r : ℕ} [NeZero r] {w : ℂ} (hw : IsPrimitiveRoot w r)
    (a : IntermediateField.adjoin ℚ ({w} : Set ℂ)) :
    ∃ y : IntermediateField.adjoin ℚ ({w} : Set ℂ),
      (∀ σ : (IntermediateField.adjoin ℚ ({w} : Set ℂ)) →ₐ[ℚ] ℂ, σ y = (Complex.normSq (σ a) : ℂ)) ∧
      (IsIntegral ℤ (a : ℂ) → IsIntegral ℤ y) := by
  obtain ⟨b,hb,hσ⟩ := star_lift hw a
  refine ⟨a*b, ?_, ?_⟩
  · intro σ
    rw [map_mul, hσ, Complex.star_def, Complex.mul_conj]
  · intro h
    apply integral_lift
    change IsIntegral ℤ ((a : ℂ) * (b : ℂ))
    rw [hb]
    exact h.mul (map_isIntegral_int (starRingEnd ℂ) h)

set_option maxHeartbeats 1500000 in
lemma supports (hm : 1 < m) (hn : 4 ≤ n) (hx : 5 ≤ n ∨ 3 ≤ m)
    (G : Subgroup (Unitary n)) [Fintype G] (hG : M m n ⊆ G) (A : Unitary n) (hA : A ∈ G) (j : Fin n) :
    (cs A j).card ≤ 2 := by
  classical
  let r := m * Fintype.card G
  have hr : r ≠ 0 := mul_ne_zero (by omega) Fintype.card_ne_zero
  let _ : NeZero r := ⟨hr⟩
  let w := Complex.exp (2 * Real.pi * Complex.I / r)
  have hw : IsPrimitiveRoot w r := Complex.isPrimitiveRoot_exp _ hr
  let K := IntermediateField.adjoin ℚ ({w} : Set ℂ)
  let _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional (root_int hr hw.pow_eq_one)
  let z := Complex.exp (2 * Real.pi * Complex.I / m)
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp _ (by omega)
  have hzK : z ∈ K := root_in_field hw (by change z ^ (m * _) = 1; rw [pow_mul, hz.pow_eq_one, one_pow])
  let Z : K := ⟨z,hzK⟩
  have hZ : IsPrimitiveRoot Z m := IsPrimitiveRoot.of_map_of_injective (f := K.val) hz K.val.injective
  have htr (B : Unitary n) (hB : B ∈ G) : B.val.trace ∈ K ∧ IsIntegral ℤ B.val.trace := by
    apply trace_info hw
    change B.val ^ (m * Fintype.card G) = 1
    rw [mul_comm, pow_mul, finite_pow G hB, one_pow]
  have extract (i : Fin n) {ζ : ℂ} (hζ : ζ ^ m = 1) : (ζ-1) * A.val i j ∈ K ∧ IsIntegral ℤ ((ζ-1)*A.val i j) := by
    let B := A * pu (Equiv.swap j i)
    have hB : B ∈ G := G.mul_mem hA (hG (pu_mem _))
    have ht := htr B hB
    have hζu := root_star (by omega : m ≠ 0) hζ
    have ht' := htr (dg i ζ hζu * B) (G.mul_mem (hG (dg_mem _ _ hζ)) hB)
    have hh := trace_diag_diff B i hζu
    change (dg i ζ hζu * B).val.trace - B.val.trace = (ζ-1) * (A * pu (Equiv.swap j i)).val i i at hh
    rw [mul_pu_apply, Equiv.symm_swap, Equiv.swap_apply_right] at hh
    rw [← hh]
    exact ⟨K.sub_mem ht'.1 ht.1, ht'.2.sub ht.2⟩
  have entry (i : Fin n) : A.val i j ∈ K := by
    have he := (extract i hz.pow_eq_one).1
    have hh := K.div_mem he (K.sub_mem hzK K.one_mem)
    rwa [mul_comm (z-1), mul_div_cancel_right₀ _ (sub_ne_zero.mpr (hz.ne_one hm))] at hh
  let u (i : Fin n) : K := ⟨A.val i j, entry i⟩
  have hs (i : Fin n) : i ∈ cs A j ↔ u i ≠ 0 := by
    rw [mem_cs]
    change K.val (u i) ≠ 0 ↔ _
    exact map_ne_zero K.val
  choose t ht htI using fun i : Fin n => square_lift hw (u i)
  have hmap (σ : K →ₐ[ℚ] ℂ) : σ (∑ i, t i) = ((∑ i, Complex.normSq (σ (u i)) : ℝ) : ℂ) := by
    rw [map_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun i _ => ht i σ)
  have hsum (σ : K →ₐ[ℚ] ℂ) : ∑ i, Complex.normSq (σ (u i)) = 1 := by
    have hval : ((∑ i, Complex.normSq (K.val (u i)) : ℝ) : ℂ) = 1 := by
      change ((∑ i, Complex.normSq (A.val i j) : ℝ) : ℂ) = 1
      exact_mod_cast sq_col A j
    have h : ∑ i, t i = 1 :=
      K.val.injective ((hmap K.val).trans (hval.trans (map_one K.val).symm))
    have H := (hmap σ).symm.trans ((congrArg σ h).trans (map_one σ))
    exact_mod_cast H
  have hweak : (cs A j).card * (m - 1) ≤ 2 * m := by
    apply bound_weak hm ⟨K.val⟩ Z hZ u _ hs hsum
    intro i k hk
    obtain ⟨y, hy, hI⟩ := square_lift hw ((Z^k-1)*u i)
    refine ⟨y, hI ?_, ?_⟩
    · apply (extract i (ζ := z^k) ?_).2
      rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    · intro σ
      calc
        σ y = (Complex.normSq (σ ((Z^k-1)*u i)) : ℂ) := hy σ
        _ = _ := by rw [map_mul, map_sub, map_pow, map_one, Complex.normSq_mul]
  have hc : (cs A j).card < n := by
    by_cases hm2 : m = 2
    · subst m
      simp at hweak
      omega
    · have h : 3 ≤ m := by omega
      by_contra! hh
      have h4 := Nat.mul_le_mul_right (m-1) (show 4 ≤ (cs A j).card by omega)
      omega
  have hzero : ∃ k, A.val k j = 0 := by
    by_contra! h0
    simp [cs, h0] at hc
  obtain ⟨l, hl⟩ := hzero
  apply bound_strong ⟨K.val⟩ u _ hs hsum
  intro i hi
  have hi0 := mem_cs.mp hi
  have hil : i ≠ l := by rintro rfl; exact hi0 hl
  have hζu := root_star (by omega : m ≠ 0) hz.pow_eq_one
  let B := A * dg j z hζu * A⁻¹
  have hB : B ∈ G := G.mul_mem (G.mul_mem hA (hG (dg_mem _ _ hz.pow_eq_one))) (G.inv_mem hA)
  have hdiff := (htr (pu (Equiv.swap i l) * B) (G.mul_mem (hG (pu_mem _)) hB)).2.sub (htr B hB).2
  have hEq := trace_swap_diff B hil
  have hC : (pu (Equiv.swap i l) * B).val.trace - B.val.trace = -2 - (z-1)*(A.val i j * star (A.val i j)) := by
    rw [hEq]
    simp only [B, conj_dg, hl, star_zero, mul_zero, zero_mul, add_zero, Matrix.one_apply, hil, hil.symm, if_false, if_true]
    ring
  have hI : IsIntegral ℤ ((((Z-1)*t i : K)) : ℂ) := by
    have H := (show IsIntegral ℤ (-2 : ℂ) by simpa using (isIntegral_intCast (R := ℤ) (B := ℂ) (n := -2))).sub hdiff
    rw [hC] at H
    have H' : (-2 : ℂ) - (-2 - (z-1)*(A.val i j * star (A.val i j))) = (z-1)*(A.val i j * star (A.val i j)) := by ring
    rw [H'] at H
    change IsIntegral ℤ ((z - 1) * K.val (t i))
    have hh : K.val (t i) = (Complex.normSq (A.val i j) : ℂ) := ht i K.val
    rw [hh]
    simpa only [Complex.star_def, Complex.mul_conj] using H
  obtain ⟨y,hy,hyI⟩ := square_lift hw ((Z-1)*t i)
  refine ⟨y, hyI hI, ?_⟩
  intro σ
  have hy' : σ y = (Complex.normSq (σ ((Z-1)*t i)) : ℂ) := hy σ
  have ht' : σ (t i) = (Complex.normSq (σ (u i)) : ℂ) := ht i σ
  rw [hy', map_mul, map_sub, map_one, ht', Complex.normSq_mul, Complex.normSq_ofReal, Complex.ofReal_re, Complex.ofReal_im]
  have hpos : 0 < Complex.normSq (σ (u i)) := Complex.normSq_pos.mpr ((map_ne_zero σ).mpr ((hs i).mp hi))
  have hpos' : 0 < Complex.normSq (σ Z - 1) := Complex.normSq_pos.mpr (sub_ne_zero.mpr ((hZ.map_of_injective σ.injective).ne_one hm))
  refine ⟨rfl, mul_pos hpos' (mul_pos hpos hpos), ?_⟩
  have hnorm : ‖σ Z‖ = 1 := norm_root (by omega) (hZ.map_of_injective σ.injective).pow_eq_one
  have hle : ‖σ Z - 1‖ ≤ 2 := by
    have hh := norm_sub_le (σ Z) (1 : ℂ)
    norm_num [hnorm] at hh
    exact hh
  have hs4 : Complex.normSq (σ Z - 1) ≤ 4 := by
    rw [← Complex.sq_norm]
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (by positivity : 0 ≤ 2 + ‖σ Z - 1‖)]
  calc
    _ ≤ 4 * (Complex.normSq (σ (u i)) * Complex.normSq (σ (u i))) := mul_le_mul_of_nonneg_right hs4 (by positivity)
    _ = _ := by ring

lemma col_exists (A : Unitary n) (j : Fin n) : ∃ i, A.val i j ≠ 0 := by
  by_contra! h
  have := sq_col A j
  simp [h] at this

lemma ip_col (A : Unitary n) (j k : Fin n) (hjk : j ≠ k) : ∑ i, star (A.val i j) * A.val i k = 0 := by
  have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => B j k) (Matrix.mem_unitaryGroup_iff'.mp A.property)
  simpa [Matrix.mul_apply, Matrix.one_apply, hjk] using h

lemma inv_ne_zero (A : Unitary n) (i j : Fin n) : A⁻¹.val i j ≠ 0 ↔ A.val j i ≠ 0 := by
  change star (A.val j i) ≠ 0 ↔ _
  simp

lemma two_subset {S : Finset (Fin n)} {a b : Fin n} (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (hS : S.card ≤ 2) : S = {a,b} := by
  have hs : ({a,b} : Finset (Fin n)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  exact (Finset.eq_of_subset_of_card_le hs (by simpa [hab] using hS)).symm

lemma overlap {A : Unitary n} {a b x : Fin n} (hab : a ≠ b) (hxa : A.val x a ≠ 0) (hxb : A.val x b ≠ 0) :
    ∃ y, y ≠ x ∧ A.val y a ≠ 0 ∧ A.val y b ≠ 0 := by
  classical
  by_contra! hh
  have hs := ip_col A a b hab
  rw [Finset.sum_eq_single x] at hs
  · exact (mul_ne_zero (by simpa using hxa) hxb) hs
  · intro i _ hi
    by_cases h : A.val i a = 0
    · simp [h]
    · simp [hh i hi h]
  · simp

lemma small_blocks (hn : 2 < n) (G : Subgroup (Unitary n))
    (perms : ∀ s : Equiv.Perm (Fin n), pu s ∈ G)
    (hc : ∀ A ∈ G, ∀ j, (cs A j).card ≤ 2)
    (A : Unitary n) (hA : A ∈ G) : IsMonomial A := by
  classical
  have H (A : Unitary n) (hA : A ∈ G) (j i k : Fin n) (hi : A.val i j ≠ 0) (hk : A.val k j ≠ 0) : i = k := by
    by_contra hik
    have hpair := two_subset hik (mem_cs.mpr hi) (mem_cs.mpr hk) (hc A hA j)
    have hnin : ∃ l : Fin n, l ≠ i ∧ l ≠ k := by
      by_contra! hh
      have hb : (Finset.univ : Finset (Fin n)) ⊆ {i,k} := fun l _ => by
        by_cases hl : l = i
        · simp [hl]
        · simp [hh l hl]
      have := Finset.card_le_card hb
      simp [hik] at this
      omega
    obtain ⟨l, hli, hlk⟩ := hnin
    have hli0 : A.val l j = 0 := by
      by_contra! hh
      have hm := mem_cs.mpr hh
      rw [hpair] at hm
      simp [hli, hlk] at hm
    have hAi := G.inv_mem hA
    have hji := (inv_ne_zero A j i).mpr hi
    have hjk := (inv_ne_zero A j k).mpr hk
    obtain ⟨b, hbj, hbi, hbk⟩ := overlap hik hji hjk
    have hjl : A⁻¹.val j l = 0 := by by_contra! h; exact (inv_ne_zero A j l).mp h hli0
    have disj (x : Fin n) (hi : A⁻¹.val x i ≠ 0) : A⁻¹.val x l = 0 := by
      by_contra! hh
      obtain ⟨y, hyx, hyi, hyl⟩ := overlap hli.symm hi hh
      have h1 := two_subset hyx (mem_cs.mpr hyi) (mem_cs.mpr hi) (hc _ hAi i)
      have hjmem : j ∈ cs A⁻¹ i := mem_cs.mpr hji
      rw [h1] at hjmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjmem
      rcases hjmem with rfl | rfl <;> contradiction
    obtain ⟨c, hcl⟩ := col_exists A⁻¹ l
    have hci : A⁻¹.val c i = 0 := by by_contra! hh; exact hcl (disj c hh)
    have hcb : c ≠ b := fun h => hbi (h ▸ hci)
    have hcj : c ≠ j := fun h => hji (h ▸ hci)
    let P := pu (Equiv.swap k l)
    let B := A⁻¹ * (P * A)
    have hB : B ∈ G := G.mul_mem hAi (G.mul_mem (perms _) hA)
    have Bval (x : Fin n) : B.val x j = A⁻¹.val x i * A.val i j + A⁻¹.val x l * A.val k j := by
      change ∑ y, A⁻¹.val x y * (pu (Equiv.swap k l) * A).val y j = _
      simp only [pu_mul_apply]
      have hsub : (∑ y, A⁻¹.val x y * A.val (Equiv.swap k l y) j) =
          ∑ y ∈ ({i,l} : Finset (Fin n)), A⁻¹.val x y * A.val (Equiv.swap k l y) j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro y _ hy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        have Hy : A.val (Equiv.swap k l y) j = 0 := by
          by_contra! hh
          have H' := mem_cs.mpr hh
          rw [hpair] at H'
          simp only [Finset.mem_insert, Finset.mem_singleton] at H'
          have hi' : Equiv.swap k l i = i := Equiv.swap_apply_of_ne_of_ne hik hli.symm
          rcases H' with h | h
          · exact hy.1 ((Equiv.swap k l).injective (h.trans hi'.symm))
          · exact hy.2 ((Equiv.swap k l).injective (h.trans (Equiv.swap_apply_right k l).symm))
        simp [Hy]
      rw [hsub, Finset.sum_insert (by simp [hli.symm]), Finset.sum_singleton,
        Equiv.swap_apply_of_ne_of_ne hik hli.symm, Equiv.swap_apply_right]
    have hjB : B.val j j ≠ 0 := by rw [Bval, hjl, zero_mul, add_zero]; exact mul_ne_zero hji hi
    have hbB : B.val b j ≠ 0 := by rw [Bval, disj b hbi, zero_mul, add_zero]; exact mul_ne_zero hbi hi
    have hcB : B.val c j ≠ 0 := by rw [Bval, hci, zero_mul, zero_add]; exact mul_ne_zero hcl hk
    have hh := two_subset hbj (mem_cs.mpr hbB) (mem_cs.mpr hjB) (hc B hB j)
    have HH := mem_cs.mpr hcB
    rw [hh] at HH
    simp [hcb,hcj] at HH
  constructor
  · intro i
    obtain ⟨j, hj⟩ := col_exists A⁻¹ i
    exact ⟨j, (inv_ne_zero A j i).mp hj, fun k hk => H _ (G.inv_mem hA) i _ _ ((inv_ne_zero A k i).mpr hk) hj⟩
  · intro j
    obtain ⟨i, hi⟩ := col_exists A j
    exact ⟨i, hi, fun k hk => H _ hA j _ _ hk hi⟩

lemma maximal_large (hm : 1 < m) (hn : 4 ≤ n) (hx : 5 ≤ n ∨ 3 ≤ m) : IsMaximal m n := by
  classical
  intro A hA
  let G := Subgroup.closure (insert A (M m n))
  apply not_finite_iff_infinite.mp
  intro hG
  let _ : Finite G := hG
  let _ : Fintype G := Fintype.ofFinite G
  have hsub : M m n ⊆ G := fun B hB => Subgroup.subset_closure (Set.mem_insert_of_mem A hB)
  exact hA (small_blocks (by omega) G (fun s => hsub (pu_mem s)) (supports hm hn hx G hsub) _ (Subgroup.subset_closure (Set.mem_insert _ _)))

noncomputable def bas (j : Fin n) : Fin n → ℂ := Pi.single j 1
def mv (A : Unitary n) (x : Fin n → ℂ) : Fin n → ℂ := A.val *ᵥ x
lemma mv_mul (A B : Unitary n) (v : Fin n → ℂ) : mv (A * B) v = mv A (mv B v) := (Matrix.mulVec_mulVec _ _ _).symm
lemma mv_bas (A : Unitary n) (j i : Fin n) : mv A (bas j) i = A.val i j := by
  rw [mv, bas, Matrix.mulVec_single_one]
  rfl

lemma finite_planes (A : Unitary n) (S : Set (Fin n → ℂ)) (hS : S.Finite)
    (hb : ∀ i : Fin n, bas i ∈ S)
    (hmaps : ∀ B ∈ insert A (M m n), Set.MapsTo (mv B) S S) :
    Finite ↥(Subgroup.closure (insert A (M m n))) := by
  classical
  let G := Subgroup.closure (insert A (M m n))
  have H (B : Unitary n) (hB : B ∈ G) : Set.MapsTo (mv B) S S := by
    induction hB using Subgroup.closure_induction with
    | mem C h => exact hmaps C h
    | one => intro x hx; simpa [mv] using hx
    | mul C D _ _ hC hD => intro x hx; rw [mv_mul]; exact hC (hD hx)
    | inv C _ hC =>
      have hf : Function.Injective (mv C) := by
        intro x y h
        have H := congrArg (mv C⁻¹) h
        simpa [← mv_mul, mv] using H
      let _ := hS.fintype
      have hs : Function.Surjective (fun x : S => (⟨mv C x, hC x.property⟩ : S)) :=
        Finite.injective_iff_surjective.mp (fun x y he => Subtype.ext (hf (congrArg Subtype.val he)))
      intro x hx
      obtain ⟨y, hy⟩ := hs ⟨x,hx⟩
      have he : mv C y.val = x := congrArg Subtype.val hy
      rw [← he, ← mv_mul, inv_mul_cancel]
      simpa [mv] using y.property
  let _ := hS.fintype
  apply Finite.of_injective (f := fun B : G => fun j : Fin n => (⟨mv B.val (bas j), H B.val B.property (hb j)⟩ : S))
  intro B C h
  apply Subtype.ext
  ext i j
  have he := congrArg (fun f : Fin n → S => (f j).val i) h
  simpa only [mv_bas] using he

noncomputable def flat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ => (n : ℂ)⁻¹
noncomputable def mix (n : ℕ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 + (z - 1) • flat n
lemma mix_one : mix n 1 = 1 := by simp [mix]

lemma mix_mul (hn : n ≠ 0) (x y : ℂ) : mix n x * mix n y = mix n (x*y) := by
  have hN : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hf : flat n * flat n = flat n := by
    ext a b
    simp [flat, Matrix.mul_apply, Finset.sum_const, nsmul_eq_mul]
    field_simp
  simp only [mix, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hf, smul_smul, add_assoc]
  rw [← add_smul, ← add_smul]
  congr 2
  ring

lemma mix_star (z : ℂ) : star (mix n z) = mix n (star z) := by
  ext a b
  by_cases hab : a = b <;> simp [mix, flat, Matrix.star_apply, hab, eq_comm]

set_option maxHeartbeats 1000000 in
lemma m1_not (hn : 1 < n) : ¬ IsMaximal 1 n := by
  classical
  intro H
  have hn0 : n ≠ 0 := by omega
  let A : Unitary n := ⟨mix n Complex.I, Matrix.mem_unitaryGroup_iff.mpr (by
    rw [mix_star, mix_mul hn0]; simp [mix_one])⟩
  have hA : A ^ 4 = 1 := by
    apply Subtype.ext
    change (mix n Complex.I) ^ 4 = 1
    have h (k : ℕ) : (mix n Complex.I) ^ k = mix n (Complex.I ^ k) := by
      induction k with
      | zero => simp [mix_one]
      | succ k ih => rw [pow_succ, ih, mix_mul hn0, pow_succ]
    rw [h, Complex.I_pow_four, mix_one]
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by intro hh; have := congrArg Fin.val hh; simp [i,j] at this
  have hI : Complex.I - 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    simp at h'
  have haij : A.val i j ≠ 0 := by
    change mix n Complex.I i j ≠ 0
    simp [mix, flat, hij, hI, hn0]
  have haii : A.val i i ≠ 0 := by
    change mix n Complex.I i i ≠ 0
    intro hh
    have hh := congrArg Complex.im hh
    simp [mix, flat, Complex.inv_im, Complex.inv_re, Complex.normSq_natCast, Complex.mul_im, hn0] at hh
  have hmono : ¬ IsMonomial A := by
    intro h
    obtain ⟨k, _, hk⟩ := h.1 i
    exact hij ((hk i haii).trans (hk j haij).symm)
  let S : Set (Fin n → ℂ) := Set.range (fun p : Fin 4 × Fin n => mv (A ^ p.1.val) (bas p.2))
  have hS : S.Finite := Set.finite_range _
  have hb (k : Fin n) : bas k ∈ S := ⟨(0,k), by simp [mv]⟩
  let _ := H A hmono
  have hf : Finite ↥(Subgroup.closure (insert A (M 1 n))) := by
    apply finite_planes A S hS hb
    intro B hB
    rw [Set.mem_insert_iff] at hB
    rcases hB with rfl | hB
    · rintro x ⟨⟨q,k⟩, rfl⟩
      by_cases hq : q.val + 1 < 4
      · refine ⟨(⟨q.val+1,hq⟩,k), ?_⟩
        change mv (A ^ (q.val+1)) (bas k) = mv A (mv (A ^ q.val) (bas k))
        rw [← mv_mul, pow_succ']
      · have hq' : q.val + 1 = 4 := by omega
        refine ⟨(0,k), ?_⟩
        change mv (A ^ 0) (bas k) = mv A (mv (A ^ q.val) (bas k))
        rw [← mv_mul, ← pow_succ', hq', hA, pow_zero]
    · have h1 (i j : Fin n) (h : B.val i j ≠ 0) : B.val i j = 1 := by
        simpa using (root_mem (m := 1) h).mp (hB.2 _ _ h)
      have comm : Commute B A := by
        show B * A = A * B
        apply Subtype.ext
        change B.val * mix n Complex.I = mix n Complex.I * B.val
        suffices hh : B.val * flat n = flat n * B.val by
          simp [mix, mul_add, add_mul, hh]
        ext a b
        obtain ⟨j, hj, hJ⟩ := hB.1.1 a
        obtain ⟨i, hi, hI⟩ := hB.1.2 b
        simp only [Matrix.mul_apply, flat, Matrix.of_apply]
        rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
        · simp [h1 _ _ hj, h1 _ _ hi]
        · intro k _ hne; have hz : B.val k b = 0 := by by_contra! h; exact hne (hI k h)
          simp [hz]
        · simp
        · intro k _ hne; have hz : B.val a k = 0 := by by_contra! h; exact hne (hJ k h)
          simp [hz]
        · simp
      rintro x ⟨⟨q,k⟩,rfl⟩
      obtain ⟨l, hl, hL⟩ := hB.1.2 k
      have hb' : mv B (bas k) = bas l := by
        funext i
        rw [mv_bas]
        by_cases h : i = l
        · subst i; simp [bas, h1 _ _ hl]
        · have hz : B.val i k = 0 := by by_contra! hh; exact h (hL i hh)
          simp [bas, Pi.single_eq_of_ne h, hz]
      refine ⟨(q,l), ?_⟩
      change mv (A ^ q.val) (bas l) = mv B (mv (A ^ q.val) (bas k))
      rw [← mv_mul, (comm.pow_right q.val).eq, mv_mul, hb']
  let _ := hf
  exact not_finite ↥(Subgroup.closure (insert A (M 1 n)))

lemma signed_shape {B : Unitary 2} (hB : B ∈ M 2 2) :
    ∃ u v : ℂ, (u = 1 ∨ u = -1) ∧ (v = 1 ∨ v = -1) ∧
      (B.val = !![u, 0; 0, v] ∨ B.val = !![0, u; v, 0]) := by
  have H (i j : Fin 2) (h : B.val i j ≠ 0) : B.val i j = 1 ∨ B.val i j = -1 := by
    exact sq_eq_one_iff.mp ((root_mem h).mp (hB.2 i j h))
  obtain ⟨k, hk, hk'⟩ := hB.1.1 0
  fin_cases k
  · have h01 : B.val 0 1 = 0 := by by_contra! h; have := hk' 1 h; simp at this
    have h10 : B.val 1 0 = 0 := by
      obtain ⟨l, _, hL⟩ := hB.1.2 0
      by_contra! h
      have he : (1 : Fin 2) = 0 := (hL 1 h).trans (hL 0 hk).symm
      exact (by decide : (1 : Fin 2) ≠ 0) he
    have hv : B.val 1 1 ≠ 0 := by
      obtain ⟨l, hl, _⟩ := hB.1.1 1
      fin_cases l
      · exact (hl h10).elim
      · exact hl
    refine ⟨_, _, H 0 0 hk, H 1 1 hv, Or.inl ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01,h10]
  · have h00 : B.val 0 0 = 0 := by by_contra! h; have := hk' 0 h; simp at this
    have h11 : B.val 1 1 = 0 := by
      obtain ⟨l, _, hL⟩ := hB.1.2 1
      by_contra! h
      have he : (1 : Fin 2) = 0 := (hL 1 h).trans (hL 0 hk).symm
      exact (by decide : (1 : Fin 2) ≠ 0) he
    have hv : B.val 1 0 ≠ 0 := by
      obtain ⟨l, hl, _⟩ := hB.1.1 1
      fin_cases l
      · exact hl
      · exact (hl h11).elim
    refine ⟨_, _, H 0 1 hk, H 1 0 hv, Or.inr ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00,h11]

set_option maxHeartbeats 3000000 in
lemma m2_not : ¬ IsMaximal 2 2 := by
  classical
  intro H
  let d := Real.sqrt 2 / 2
  let c : ℂ := d
  have hd : d * d = 1/2 := by
    dsimp [d]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hc : c * c = 1/2 := by
    change (d : ℂ) * (d : ℂ) = 1/2
    rw [← Complex.ofReal_mul, hd, Complex.ofReal_div, Complex.ofReal_one]
    norm_num
  have hc0 : c ≠ 0 := by intro h; rw [h] at hc; norm_num at hc
  have hs : (starRingEnd ℂ) c = c := by simp [c]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![c, -c; c, c]
  let A : Unitary 2 := ⟨B, Matrix.mem_unitaryGroup_iff.mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, hs, hc])⟩
  have hmono : ¬ IsMonomial A := by
    intro h
    obtain ⟨k, _, hk⟩ := h.1 0
    have h0 : A.val 0 0 ≠ 0 := hc0
    have h1 : A.val 0 1 ≠ 0 := neg_ne_zero.mpr hc0
    have he : (0 : Fin 2) = 1 := (hk 0 h0).trans (hk 1 h1).symm
    exact (by decide : (0 : Fin 2) ≠ 1) he
  let S : Set (Fin 2 → ℂ) := {![1,0], ![0,1], ![-1,0], ![0,-1], ![c,c], ![-c,c], ![-c,-c], ![c,-c]}
  have hf : S.Finite := by simp [S]
  have hb (i : Fin 2) : bas i ∈ S := by
    fin_cases i
    · change bas (0 : Fin 2) ∈ S
      have he : bas (0 : Fin 2) = ![1,0] := by ext j; fin_cases j <;> simp [bas]
      simp [he,S]
    · change bas (1 : Fin 2) ∈ S
      have he : bas (1 : Fin 2) = ![0,1] := by ext j; fin_cases j <;> simp [bas]
      simp [he,S]
  let _ := H A hmono
  have hfin : Finite ↥(Subgroup.closure (insert A (M 2 2))) := by
    apply finite_planes A S hf hb
    intro C hC
    rw [Set.mem_insert_iff] at hC
    have mv2 (D : Unitary 2) (x y : ℂ) : mv D ![x,y] = ![D.val 0 0*x+D.val 0 1*y,D.val 1 0*x+D.val 1 1*y] := by
      ext i
      fin_cases i <;> simp [mv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rcases hC with rfl | hC
    · intro x hx
      change x = _ ∨ x = _ ∨ x = _ ∨ x = _ ∨ x = _ ∨ x = _ ∨ x = _ ∨ x = _ at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [mv2, A, B, hc, S]
    · obtain ⟨u,v,hu,hv,hm⟩ := signed_shape hC
      intro x hx
      change x = _ ∨ x = _ ∨ x = _ ∨ x = _ ∨ x = _ ∨ x = _ ∨ x = _ ∨ x = _ at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> rcases hm with hm|hm <;>
        simp [mv2, hm, S]
  let _ := hfin
  exact not_finite ↥(Subgroup.closure (insert A (M 2 2)))

end OMA.TensorMax

open OMA.S_mo_424864 OMA.TensorMax in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424864.main) := by
  intro h
  apply h
  intro m a b hm ha hb hA hB
  have hm' : 1 < m := by
    by_contra! h1
    have he : m = 1 := by omega
    subst m
    exact m1_not ha hA
  have hab : 4 ≤ a*b := Nat.mul_le_mul (show 2 ≤ a by omega) (show 2 ≤ b by omega)
  apply maximal_large hm' hab
  by_cases h5 : 5 ≤ a*b
  · exact Or.inl h5
  · apply Or.inr
    by_contra! h3
    have he : m = 2 := by omega
    have h2 : a = 2 := by
      by_contra! ha2
      have hh := Nat.mul_le_mul (show 3 ≤ a by omega) (show 2 ≤ b by omega)
      omega
    subst m a
    exact m2_not hA
