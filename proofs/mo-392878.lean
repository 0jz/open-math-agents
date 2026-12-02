import OMAStatements.S_mo_392878

open OMA.S_mo_392878 Matrix

private def J0 : Matrix (Fin 6) (Fin 6) ℚ := fun i j =>
  match i.val, j.val with
  | 0, 1 => -1 | 1, 0 => 1
  | 2, 3 => -1 | 3, 2 => 1
  | 4, 5 => -1 | 5, 4 => 1
  | _, _ => 0

private lemma J0_mul_self : J0 * J0 = -1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> simp [J0]

private lemma J0_transpose : J0ᵀ = -J0 := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> simp [J0]

theorem OMA.solution : type_of% @OMA.S_mo_392878.main := by
  constructor
  · -- 1 ∈ HRSet
    refine ⟨fun _ => J0, ?_, ?_, ?_⟩
    · intro _
      dsimp only
      rw [J0_transpose, neg_mul, J0_mul_self, neg_neg]
    · intro _
      exact J0_mul_self
    · intro i j hij
      exfalso
      exact hij (Subsingleton.elim i j)
  · -- upperBounds HRSet 1
    rintro m ⟨A, _, hsq, hanti⟩
    by_contra hm
    have hm2 : 2 ≤ m := by omega
    let I : Matrix (Fin 6) (Fin 6) ℚ := A ⟨0, by omega⟩
    let J : Matrix (Fin 6) (Fin 6) ℚ := A ⟨1, by omega⟩
    let K : Matrix (Fin 6) (Fin 6) ℚ := I * J
    have hI2 : I * I = -1 := hsq ⟨0, by omega⟩
    have hJ2 : J * J = -1 := hsq ⟨1, by omega⟩
    have hJI : J * I = -K := by
      have h := hanti ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
      exact eq_neg_of_add_eq_zero_right h
    have hIK : I * K = -J := by
      calc I * K = (I * I) * J := by simp [K, Matrix.mul_assoc]
        _ = -J := by rw [hI2]; simp
    have hKI : K * I = J := by
      calc K * I = I * (J * I) := by simp [K, Matrix.mul_assoc]
        _ = I * (-K) := by rw [hJI]
        _ = -(I * K) := by simp
        _ = J := by rw [hIK, neg_neg]
    have hKJ : K * J = -I := by
      calc K * J = I * (J * J) := by simp [K, Matrix.mul_assoc]
        _ = -I := by rw [hJ2]; simp
    have hJK : J * K = I := by
      calc J * K = (J * I) * J := by simp [K, Matrix.mul_assoc]
        _ = (-K) * J := by rw [hJI]
        _ = -(K * J) := by simp
        _ = I := by rw [hKJ, neg_neg]
    have hK2 : K * K = -1 := by
      calc K * K = (K * I) * J := by simp [K, Matrix.mul_assoc]
        _ = J * J := by rw [hKI]
        _ = -1 := hJ2
    let M : ℚ → ℚ → ℚ → ℚ → Matrix (Fin 6) (Fin 6) ℚ :=
      fun a b c d => a • (1 : Matrix (Fin 6) (Fin 6) ℚ) + b • I + c • J + d • K
    have hM_mul : ∀ a b c d x y z w : ℚ,
        M a b c d * M x y z w =
          M (a * x - b * y - c * z - d * w)
            (a * y + b * x + c * w - d * z)
            (a * z - b * w + c * x + d * y)
            (a * w + b * z - c * y + d * x) := by
      intro a b c d x y z w
      dsimp only [M]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hI2, hJ2, hJI, hIK, hKI, hKJ, hJK, hK2,
        smul_neg, ← neg_smul]
      module
    have hM_conj : ∀ a b c d : ℚ,
        M a (-b) (-c) (-d) * M a b c d = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • 1 := by
      intro a b c d
      rw [hM_mul]
      have h1 : a * a - -b * b - -c * c - -d * d = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by ring
      have h2 : a * b + -b * a + -c * d - -d * c = 0 := by ring
      have h3 : a * c - -b * d + -c * a + -d * b = 0 := by ring
      have h4 : a * d + -b * c - -c * b + -d * a = 0 := by ring
      rw [h1, h2, h3, h4]
      simp [M]
    let f : (Fin 6 → ℚ) → (Fin 4 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ) := fun v =>
      { toFun := fun q => M (q 0) (q 1) (q 2) (q 3) *ᵥ v
        map_add' := fun p q => by
          have hadd : M (p 0 + q 0) (p 1 + q 1) (p 2 + q 2) (p 3 + q 3) =
              M (p 0) (p 1) (p 2) (p 3) + M (q 0) (q 1) (q 2) (q 3) := by
            dsimp only [M]; module
          simp only [Pi.add_apply, hadd, Matrix.add_mulVec]
        map_smul' := fun r q => by
          have hsm : M (r * q 0) (r * q 1) (r * q 2) (r * q 3) =
              r • M (q 0) (q 1) (q 2) (q 3) := by
            dsimp only [M]; module
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hsm, Matrix.smul_mulVec] }
    have hf_inj : ∀ v : Fin 6 → ℚ, v ≠ 0 → Function.Injective (f v) := by
      intro v hv
      rw [injective_iff_map_eq_zero]
      intro q hq
      have hmul : ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2) • v = 0 := by
        calc
          ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2) • v
              = ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2) • ((1 : Matrix (Fin 6) (Fin 6) ℚ) *ᵥ v) := by
                simp
          _ = (((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2) • (1 : Matrix (Fin 6) (Fin 6) ℚ)) *ᵥ v := by
                rw [Matrix.smul_mulVec]
          _ = (M (q 0) (-(q 1)) (-(q 2)) (-(q 3)) * M (q 0) (q 1) (q 2) (q 3)) *ᵥ v := by
                rw [hM_conj]
          _ = M (q 0) (-(q 1)) (-(q 2)) (-(q 3)) *ᵥ (M (q 0) (q 1) (q 2) (q 3) *ᵥ v) := by
                rw [Matrix.mulVec_mulVec]
          _ = 0 := by
                change M (q 0) (-(q 1)) (-(q 2)) (-(q 3)) *ᵥ (f v q) = 0
                rw [hq, Matrix.mulVec_zero]
      have hsum : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2 = 0 :=
        (smul_eq_zero.mp hmul).resolve_right hv
      ext i
      fin_cases i <;>
        (dsimp; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)])
    have hfinrank_W : ∀ v : Fin 6 → ℚ, v ≠ 0 →
        Module.finrank ℚ (LinearMap.range (f v)) = 4 := by
      intro v hv
      rw [LinearMap.finrank_range_of_inj (hf_inj v hv), Module.finrank_fin_fun]
    have hW_closed : ∀ v : Fin 6 → ℚ, ∀ a b c d : ℚ, ∀ w ∈ LinearMap.range (f v),
        M a b c d *ᵥ w ∈ LinearMap.range (f v) := by
      rintro v a b c d _ ⟨q, rfl⟩
      refine ⟨![a * q 0 - b * q 1 - c * q 2 - d * q 3,
                a * q 1 + b * q 0 + c * q 3 - d * q 2,
                a * q 2 - b * q 3 + c * q 0 + d * q 1,
                a * q 3 + b * q 2 - c * q 1 + d * q 0], ?_⟩
      change M _ _ _ _ *ᵥ v = M a b c d *ᵥ (M (q 0) (q 1) (q 2) (q 3) *ᵥ v)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [Matrix.mulVec_mulVec, hM_mul]
    let v1 : Fin 6 → ℚ := Pi.single 0 1
    have hv1 : v1 ≠ 0 := by
      intro h
      have h0 : v1 0 = 0 := congrFun h 0
      simp [v1] at h0
    have hW1_dim : Module.finrank ℚ (LinearMap.range (f v1)) = 4 := hfinrank_W v1 hv1
    have hW1_ne_top : LinearMap.range (f v1) ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top, Module.finrank_fin_fun] at hW1_dim
      omega
    have hexists : ∃ v2 : Fin 6 → ℚ, v2 ∉ LinearMap.range (f v1) := by
      by_contra hall
      push Not at hall
      exact hW1_ne_top (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨v2, hv2_not⟩ := hexists
    have hv2 : v2 ≠ 0 := fun h => hv2_not (h ▸ Submodule.zero_mem _)
    have hW2_dim : Module.finrank ℚ (LinearMap.range (f v2)) = 4 := hfinrank_W v2 hv2
    have hdisj : LinearMap.range (f v1) ⊓ LinearMap.range (f v2) = ⊥ := by
      rw [eq_bot_iff]
      intro w ⟨hw1, hw2⟩
      by_contra hw0
      rcases hw2 with ⟨q, hqw⟩
      have hs : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2 ≠ 0 := by
        intro h0
        have hq0 : q = 0 := by
          ext i
          fin_cases i <;>
            (dsimp; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)])
        apply hw0
        rw [← hqw, hq0, map_zero]
        exact Submodule.zero_mem _
      set s : ℚ := (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2
      have hv2_eq : v2 = s⁻¹ • (M (q 0) (-(q 1)) (-(q 2)) (-(q 3)) *ᵥ w) := by
        have h1 : M (q 0) (-(q 1)) (-(q 2)) (-(q 3)) *ᵥ w = s • v2 := by
          rw [← hqw]
          change M (q 0) (-(q 1)) (-(q 2)) (-(q 3)) *ᵥ (M (q 0) (q 1) (q 2) (q 3) *ᵥ v2) = s • v2
          rw [Matrix.mulVec_mulVec, hM_conj, Matrix.smul_mulVec, Matrix.one_mulVec]
        rw [h1, inv_smul_smul₀ hs]
      apply hv2_not
      rw [hv2_eq]
      exact Submodule.smul_mem _ s⁻¹ (hW_closed v1 _ _ _ _ w hw1)
    let Wsup : Submodule ℚ (Fin 6 → ℚ) := LinearMap.range (f v1) ⊔ LinearMap.range (f v2)
    have hsum_dim := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (f v1)) (LinearMap.range (f v2))
    rw [hdisj, finrank_bot, add_zero, hW1_dim, hW2_dim] at hsum_dim
    have hle : Module.finrank ℚ Wsup ≤ 6 := by
      have := Submodule.finrank_le Wsup
      simpa [Module.finrank_fin_fun] using this
    change Module.finrank ℚ Wsup = 4 + 4 at hsum_dim
    omega
