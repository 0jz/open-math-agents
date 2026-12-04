import OMAStatements.S_arxiv_1907_04714

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_04714.main := by
  intro E F _ _ _ _ _ _ a b ha hb hab
  have hab_apply : ∀ y : F, a (b y) = y := fun y =>
    congrArg (fun f : F →L[ℂ] F => f y) hab
  have hnorm : ∀ y : F, ‖b y‖ = ‖y‖ := fun y => by
    have h1 : ‖y‖ ≤ ‖b y‖ := calc
      ‖y‖ = ‖a (b y)‖ := by rw [hab_apply]
      _ ≤ ‖a‖ * ‖b y‖ := a.le_opNorm (b y)
      _ ≤ 1 * ‖b y‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ = ‖b y‖ := one_mul _
    have h2 : ‖b y‖ ≤ ‖y‖ := calc
      ‖b y‖ ≤ ‖b‖ * ‖y‖ := b.le_opNorm y
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = ‖y‖ := one_mul _
    exact le_antisymm h2 h1
  let L : F →ₗᵢ[ℂ] E := { toLinearMap := b.toLinearMap, norm_map' := hnorm }
  have hinner : ∀ x y : F, @inner ℂ E _ (b x) (b y) = @inner ℂ F _ x y :=
    fun x y => L.inner_map_map x y
  constructor
  · ext y
    refine ext_inner_right ℂ fun z => ?_
    change @inner ℂ F _ (ContinuousLinearMap.adjoint b (b y)) z = @inner ℂ F _ y z
    rw [ContinuousLinearMap.adjoint_inner_left, hinner]
  · have hadj : ContinuousLinearMap.adjoint a = b := by
      ext y
      have ha_adj : ‖ContinuousLinearMap.adjoint a y‖ ≤ ‖y‖ := by
        have hsq' : ‖ContinuousLinearMap.adjoint a y‖ ^ 2 ≤
            ‖y‖ * ‖ContinuousLinearMap.adjoint a y‖ := calc
          ‖ContinuousLinearMap.adjoint a y‖ ^ 2
            = RCLike.re (@inner ℂ E _ (ContinuousLinearMap.adjoint a y)
                (ContinuousLinearMap.adjoint a y)) := by
              rw [inner_self_eq_norm_sq_to_K]
              simp [← Complex.ofReal_pow]
          _ = RCLike.re (@inner ℂ F _ y (a (ContinuousLinearMap.adjoint a y))) := by
              rw [ContinuousLinearMap.adjoint_inner_left]
          _ ≤ ‖@inner ℂ F _ y (a (ContinuousLinearMap.adjoint a y))‖ := RCLike.re_le_norm _
          _ ≤ ‖y‖ * ‖a (ContinuousLinearMap.adjoint a y)‖ := norm_inner_le_norm _ _
          _ ≤ ‖y‖ * (‖a‖ * ‖ContinuousLinearMap.adjoint a y‖) :=
              mul_le_mul_of_nonneg_left (a.le_opNorm _) (norm_nonneg _)
          _ ≤ ‖y‖ * (1 * ‖ContinuousLinearMap.adjoint a y‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) (norm_nonneg _)
          _ = ‖y‖ * ‖ContinuousLinearMap.adjoint a y‖ := by ring
        by_cases h0 : ‖ContinuousLinearMap.adjoint a y‖ = 0
        · rw [h0]; exact norm_nonneg y
        · have hpos : 0 < ‖ContinuousLinearMap.adjoint a y‖ :=
            lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          nlinarith
      have hsq : ‖ContinuousLinearMap.adjoint a y - b y‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq (𝕜 := ℂ)]
        have hre : RCLike.re (@inner ℂ E _ (ContinuousLinearMap.adjoint a y) (b y)) = ‖y‖ ^ 2 := by
          rw [ContinuousLinearMap.adjoint_inner_left, hab_apply, inner_self_eq_norm_sq_to_K]
          simp [← Complex.ofReal_pow]
        rw [hre, hnorm y]
        nlinarith [norm_nonneg (ContinuousLinearMap.adjoint a y), norm_nonneg y]
      have hzero : ‖ContinuousLinearMap.adjoint a y - b y‖ = 0 := by
        nlinarith [norm_nonneg (ContinuousLinearMap.adjoint a y - b y)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
    rw [← hadj, ContinuousLinearMap.adjoint_adjoint]
