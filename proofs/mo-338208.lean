import OMAStatements.S_mo_338208

open OMA.S_mo_338208

private lemma range_eq_span_basis {n : ℕ} (Q : V n →ₗ[ℝ] V n) :
    Submodule.span ℝ (Set.range (fun i : Fin n => Q (Pi.basisFun ℝ (Fin n) i))) =
      LinearMap.range Q := by
  have hspan : Submodule.span ℝ (Set.range (Pi.basisFun ℝ (Fin n))) = ⊤ :=
    (Pi.basisFun ℝ (Fin n)).span_eq
  rw [LinearMap.range_eq_map, ← hspan, Submodule.map_span, ← Set.range_comp]
  rfl

private lemma range_rowStep {n : ℕ} (P : V n →ₗ[ℝ] V n) (a : V n →ₗ[ℝ] ℝ) :
    LinearMap.range (rowStep P a) = LinearMap.range P ⊓ LinearMap.ker a := by
  classical
  unfold rowStep
  split_ifs with h
  · set u : V n := P (Pi.basisFun ℝ (Fin n) h.choose)
    have hau : a u ≠ 0 := h.choose_spec
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      rw [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker]
      refine ⟨⟨x - ((a u)⁻¹ * a (P x)) • Pi.basisFun ℝ (Fin n) h.choose, ?_⟩, ?_⟩
      · simp [map_sub, map_smul, u, smul_eq_mul]
      · simp only [LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, smul_eq_mul, map_sub, map_smul]
        rw [mul_right_comm, inv_mul_cancel₀ hau, one_mul, sub_self]
    · rintro y ⟨⟨x, rfl⟩, hy⟩
      refine ⟨x, ?_⟩
      simp [LinearMap.mem_ker.mp hy]
  · push Not at h
    have hle : LinearMap.range P ≤ LinearMap.ker a := by
      rw [← range_eq_span_basis P, Submodule.span_le]
      rintro y ⟨i, rfl⟩
      exact h i
    exact (inf_of_le_left hle).symm

private lemma range_foldl_rowStep {n : ℕ} (rows : List (V n →ₗ[ℝ] ℝ))
    (P : V n →ₗ[ℝ] V n) :
    LinearMap.range (rows.foldl rowStep P) =
      LinearMap.range P ⊓ ⨅ a : {a // a ∈ rows}, LinearMap.ker a.val := by
  induction rows generalizing P with
  | nil =>
    simp only [List.foldl_nil]
    have htop : (⨅ a : {a // a ∈ ([] : List (V n →ₗ[ℝ] ℝ))}, LinearMap.ker a.val) = ⊤ :=
      eq_top_iff.mpr (le_iInf fun ⟨_, ha⟩ => absurd ha (by simp))
    rw [htop, inf_top_eq]
  | cons a as ih =>
    simp only [List.foldl_cons]
    rw [ih (rowStep P a), range_rowStep]
    have hi : (⨅ b : {b // b ∈ a :: as}, LinearMap.ker b.val) =
        LinearMap.ker a ⊓ ⨅ b : {b // b ∈ as}, LinearMap.ker b.val := by
      apply le_antisymm
      · refine le_inf (iInf_le _ (⟨a, List.mem_cons_self⟩ : {b // b ∈ a :: as})) ?_
        refine le_iInf fun ⟨b, hb⟩ =>
          iInf_le _ (⟨b, List.mem_cons_of_mem a hb⟩ : {b // b ∈ a :: as})
      · refine le_iInf fun ⟨b, hb⟩ => ?_
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact inf_le_left
        · exact inf_le_of_right_le (iInf_le _ (⟨b, hb'⟩ : {b // b ∈ as}))
    rw [hi, inf_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_338208.main := by
  intro n rows
  rw [range_eq_span_basis, kernelColumns, range_foldl_rowStep, LinearMap.range_id, top_inf_eq]
