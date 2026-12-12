import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2

/-!
# Proof of Erdos101.erdos_101.R9.H2.R5.H2.R1.H1.R2.H1

Using the moment curve `v ↦ v 0 + t * v 1 + t^2 * v 2`, a nonzero vector in `ℝ^3`
has at most 2 roots in `t`, so any finite set of nonzero vectors is avoided by
some linear functional. Applying this twice gives `g` avoiding `V` and `f`
separating normalized pairs.
-/

open Polynomial

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2.H1 := by
  classical
  intro V hV0 hVindep
  let L : ℝ → (Fin 3 → ℝ) →ₗ[ℝ] ℝ := fun t =>
    { toFun := fun v => v 0 + t * v 1 + t ^ 2 * v 2
      map_add' := fun u v => by simp; ring
      map_smul' := fun c v => by simp; ring }
  have hexists_avoid : ∀ S : Finset (Fin 3 → ℝ), (∀ w ∈ S, w ≠ 0) →
      ∃ t : ℝ, ∀ w ∈ S, L t w ≠ 0 := by
    intro S hS
    let P : (Fin 3 → ℝ) → ℝ[X] := fun w =>
      C (w 0) + C (w 1) * X + C (w 2) * X ^ 2
    have hP_ne0 : ∀ w ∈ S, P w ≠ 0 := by
      intro w hw h0
      apply hS w hw
      ext i
      have hcoeff : ∀ k : ℕ, (P w).coeff k = 0 := fun k => by rw [h0, coeff_zero]
      match i with
      | 0 =>
        have h := hcoeff 0
        simp [P, coeff_X_zero, coeff_X_pow] at h
        exact h
      | 1 =>
        have h := hcoeff 1
        simp [P, coeff_X, coeff_X_pow] at h
        exact h
      | 2 =>
        have h := hcoeff 2
        simp [P, coeff_X, coeff_X_pow] at h
        exact h
    have hP_eval : ∀ w t, (P w).eval t = L t w := by
      intro w t
      simp [P, L]
      ring
    let bad : Finset ℝ := S.biUnion (fun w => (P w).roots.toFinset)
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ bad := by
      by_cases hne : bad.Nonempty
      · refine ⟨bad.max' hne + 1, fun hm => ?_⟩
        have hle := Finset.le_max' bad _ hm
        linarith
      · exact ⟨0, fun hm => hne ⟨0, hm⟩⟩
    refine ⟨t, fun w hw hzero => ht ?_⟩
    refine Finset.mem_biUnion.mpr ⟨w, hw, Multiset.mem_toFinset.mpr ?_⟩
    rw [mem_roots (hP_ne0 w hw), IsRoot.def, hP_eval]
    exact hzero
  obtain ⟨t₁, ht₁⟩ := hexists_avoid V hV0
  let g := L t₁
  have hg : ∀ v ∈ V, g v ≠ 0 := ht₁
  let diffs : Finset (Fin 3 → ℝ) :=
    ((V ×ˢ V).filter (fun p => p.1 ≠ p.2)).image
      (fun p => (g p.1)⁻¹ • p.1 - (g p.2)⁻¹ • p.2)
  have hdiffs0 : ∀ w ∈ diffs, w ≠ 0 := by
    intro w hw h0
    rcases Finset.mem_image.mp hw with ⟨⟨u, v⟩, huv, rfl⟩
    rcases Finset.mem_filter.mp huv with ⟨huv_prod, huv_ne⟩
    rcases Finset.mem_product.mp huv_prod with ⟨huV, hvV⟩
    have heq : (g u)⁻¹ • u = (g v)⁻¹ • v := sub_eq_zero.mp h0
    have hu_eq : u = (g u * (g v)⁻¹) • v := by
      calc u = g u • ((g u)⁻¹ • u) := by rw [smul_smul, mul_inv_cancel₀ (hg u huV), one_smul]
        _ = g u • ((g v)⁻¹ • v) := by rw [heq]
        _ = (g u * (g v)⁻¹) • v := by rw [smul_smul]
    exact hVindep u huV v hvV huv_ne (g u * (g v)⁻¹) hu_eq
  obtain ⟨t₂, ht₂⟩ := hexists_avoid diffs hdiffs0
  let f := L t₂
  refine ⟨f, g, hg, ?_⟩
  intro u hu v hv hEq
  have huV : u ∈ V := Finset.mem_coe.mp hu
  have hvV : v ∈ V := Finset.mem_coe.mp hv
  by_contra huv_ne
  have hw_mem : (g u)⁻¹ • u - (g v)⁻¹ • v ∈ diffs :=
    Finset.mem_image.mpr ⟨(u, v),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huV, hvV⟩, huv_ne⟩, rfl⟩
  have hne0 : f ((g u)⁻¹ • u - (g v)⁻¹ • v) ≠ 0 := ht₂ _ hw_mem
  have hzero : f ((g u)⁻¹ • u - (g v)⁻¹ • v) = 0 := by
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only at hEq
    have : (g u)⁻¹ * f u = f u / g u := by ring
    have : (g v)⁻¹ * f v = f v / g v := by ring
    linarith
  exact hne0 hzero
