import OMAStatements.S_mo_114156
import Mathlib

namespace OMA.S_mo_114156

universe u v w z

private lemma norm_le_norm_apply {𝕜 : Type w} [RCLike 𝕜] {X : Type u} {K : Type v}
    [TopologicalSpace X] [TopologicalSpace K] [CompactSpace X] [T2Space X]
    [CompactSpace K] [T2Space K] (p : C(X, K)) (σ : C(K, K)) (ρ : C(X, X))
    (hp : IsProjectiveCover p) (hσ_inv : Function.Involutive σ)
    (hρ_inv : Function.Involutive ρ) (hρ_free : ∀ x, ρ x ≠ x)
    (h : ∀ x, p (ρ x) = σ (p x))
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (r : odd 𝕜 ρ →L[𝕜] Z)
    (hr : ‖r‖ ≤ 1) (hiso : Isometry (fun f : odd 𝕜 σ ↦ r (pullback 𝕜 p σ ρ h f)))
    (g : odd 𝕜 ρ) : ‖g‖ ≤ ‖r g‖ := by
  by_cases hg0 : g = 0
  · simp [hg0]
  have hgnorm_pos : 0 < ‖g‖ := norm_pos_iff.2 hg0
  have hneX : Nonempty X := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    apply hg0
    ext x
    exact (IsEmpty.false x).elim
  obtain ⟨x₀, hx₀⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (g.val.continuous.norm.continuousOn)
  have hgx₀_norm : ‖g.val x₀‖ = ‖g‖ := by
    apply le_antisymm
    · exact ContinuousMap.norm_coe_le_norm g.val x₀
    · change ‖g.val‖ ≤ ‖g.val x₀‖
      rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      intro x
      exact hx₀.2 (Set.mem_univ x)
  have hgx₀_ne : g.val x₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hgx₀_norm; linarith
  let α : 𝕜 := (g.val x₀)⁻¹
  have hα_norm : ‖α‖ = ‖g‖⁻¹ := by
    simp [α, hgx₀_norm]
  let g₁ : odd 𝕜 ρ := α • g
  have hg₁_norm : ‖g₁‖ = 1 := by
    rw [norm_smul, hα_norm, inv_mul_cancel₀ hgnorm_pos.ne']
  have hg₁_x₀ : g₁.val x₀ = 1 := by
    change α * g.val x₀ = 1
    exact inv_mul_cancel₀ hgx₀_ne
  suffices h1 : 1 ≤ ‖r g₁‖ by
    have hrg₁ : ‖r g₁‖ = ‖g‖⁻¹ * ‖r g‖ := by
      rw [show r g₁ = α • r g from map_smul r α g, norm_smul, hα_norm]
    rw [hrg₁] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hgnorm_pos.le
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hgnorm_pos.ne', one_mul] at hmul
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hU1_open : IsOpen {x : X | ‖g₁.val x - 1‖ < ε} :=
    isOpen_lt (g₁.val.continuous.sub continuous_const).norm continuous_const
  have hU1_mem : x₀ ∈ {x : X | ‖g₁.val x - 1‖ < ε} := by
    simp [hg₁_x₀, hε]
  obtain ⟨W₁, W₂, hW₁_open, hW₂_open, hx₀W₁, hρx₀W₂, hWdisj⟩ :=
    t2_separation (hρ_free x₀).symm
  let U : Set X := {x : X | ‖g₁.val x - 1‖ < ε} ∩ W₁ ∩ ρ ⁻¹' W₂
  have hU_open : IsOpen U :=
    (hU1_open.inter hW₁_open).inter (hW₂_open.preimage ρ.continuous)
  have hx₀U : x₀ ∈ U := ⟨⟨hU1_mem, hx₀W₁⟩, hρx₀W₂⟩
  have hU_disj : ∀ x ∈ U, ρ x ∉ U := by
    intro x hx hρx
    have hxW₁ : x ∈ W₁ := hx.1.2
    have hρxW₁ : ρ x ∈ W₁ := hρx.1.2
    have hρxW₂ : ρ x ∈ W₂ := hx.2
    exact Set.disjoint_left.1 hWdisj hρxW₁ hρxW₂
  have hUc_closed : IsClosed (Uᶜ : Set X) := hU_open.isClosed_compl
  have hpUc_closed : IsClosed (p '' (Uᶜ : Set X)) :=
    (hUc_closed.isCompact.image p.continuous).isClosed
  let V : Set K := (p '' (Uᶜ : Set X))ᶜ
  have hV_open : IsOpen V := hpUc_closed.isOpen_compl
  have hV_ne : V.Nonempty := by
    by_contra hVe
    rw [Set.not_nonempty_iff_eq_empty] at hVe
    have hsurj : p '' (Uᶜ : Set X) = Set.univ := by
      have := congrArg compl hVe
      simpa [V] using this
    have hall : (Uᶜ : Set X) = Set.univ := hp.2.2 (Uᶜ) hUc_closed hsurj
    have : x₀ ∈ (Uᶜ : Set X) := by rw [hall]; trivial
    exact this hx₀U
  have hpV_sub : p ⁻¹' V ⊆ U := by
    intro x hx
    by_contra hxU
    exact hx ⟨x, hxU, rfl⟩
  have hV_disj : ∀ y ∈ V, σ y ∉ V := by
    intro y hy hσy
    obtain ⟨x, rfl⟩ := hp.2.1 y
    have hxU : x ∈ U := hpV_sub hy
    have hρxU : ρ x ∈ U := hpV_sub (by simpa [Set.mem_preimage, h x] using hσy)
    exact hU_disj x hxU hρxU
  obtain ⟨y₀, hy₀V⟩ := hV_ne
  obtain ⟨φ, hφ_zero, hφ_one, hφ_Icc⟩ := exists_continuous_zero_one_of_isClosed
    hV_open.isClosed_compl isClosed_singleton
    (Set.disjoint_singleton_right.2 (fun h => h hy₀V))
  let f : odd 𝕜 σ :=
    ⟨⟨fun y => ((φ y - φ (σ y) : ℝ) : 𝕜),
      RCLike.continuous_ofReal.comp (φ.continuous.sub (φ.continuous.comp σ.continuous))⟩,
      fun y => by
        change ((φ (σ y) - φ (σ (σ y)) : ℝ) : 𝕜) = -((φ y - φ (σ y) : ℝ) : 𝕜)
        rw [hσ_inv y, ← map_neg]
        congr 1
        ring⟩
  have hf_norm : ‖f‖ = 1 := by
    apply le_antisymm
    · change ‖f.val‖ ≤ 1
      rw [ContinuousMap.norm_le _ zero_le_one]
      intro y
      change ‖((φ y - φ (σ y) : ℝ) : 𝕜)‖ ≤ 1
      rw [RCLike.norm_ofReal, abs_le]
      have h1 := hφ_Icc y
      have h2 := hφ_Icc (σ y)
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · have hy₀_val : f.val y₀ = 1 := by
        change ((φ y₀ - φ (σ y₀) : ℝ) : 𝕜) = 1
        have h1 : φ y₀ = 1 := hφ_one rfl
        have h2 : φ (σ y₀) = 0 := hφ_zero (hV_disj y₀ hy₀V)
        simp [h1, h2]
      have := ContinuousMap.norm_coe_le_norm f.val y₀
      rwa [hy₀_val, norm_one] at this
  have hrf_norm : ‖r (pullback 𝕜 p σ ρ h f)‖ = 1 := by
    have hdist := hiso.dist_eq f 0
    simp only [map_zero, dist_zero_right] at hdist
    rw [hdist, hf_norm]
  let pf : odd 𝕜 ρ := pullback 𝕜 p σ ρ h f
  have hdiff_norm : ‖(2 : 𝕜) • pf - g₁‖ ≤ 1 + ε := by
    change ‖((2 : 𝕜) • pf - g₁).val‖ ≤ 1 + ε
    rw [ContinuousMap.norm_le _ (by linarith)]
    intro x
    by_cases hxV : p x ∈ V
    · have hxU : x ∈ U := hpV_sub hxV
      have hφ_σ : φ (σ (p x)) = 0 := hφ_zero (hV_disj (p x) hxV)
      have hpf_x : pf.val x = ((φ (p x) : ℝ) : 𝕜) := by
        change ((φ (p x) - φ (σ (p x)) : ℝ) : 𝕜) = ((φ (p x) : ℝ) : 𝕜)
        simp [hφ_σ]
      have hval : ((2 : 𝕜) • pf - g₁).val x =
          (((2 * φ (p x) - 1 : ℝ) : 𝕜)) + (1 - g₁.val x) := by
        change (2 : 𝕜) * pf.val x - g₁.val x = _
        rw [hpf_x]
        push_cast
        ring
      rw [hval]
      have h1 : ‖((2 * φ (p x) - 1 : ℝ) : 𝕜)‖ ≤ 1 := by
        rw [RCLike.norm_ofReal, abs_le]
        have hI := hφ_Icc (p x)
        constructor <;> linarith [hI.1, hI.2]
      have h2 : ‖1 - g₁.val x‖ < ε := by
        rw [norm_sub_rev]
        exact hxU.1.1
      calc
        ‖((2 * φ (p x) - 1 : ℝ) : 𝕜) + (1 - g₁.val x)‖
            ≤ ‖((2 * φ (p x) - 1 : ℝ) : 𝕜)‖ + ‖1 - g₁.val x‖ := norm_add_le _ _
        _ ≤ 1 + ε := by linarith
    · by_cases hxσV : σ (p x) ∈ V
      · have hρxV : p (ρ x) ∈ V := by rwa [h x]
        have hρxU : ρ x ∈ U := hpV_sub hρxV
        have hφ_x : φ (p x) = 0 := hφ_zero hxV
        have hpf_x : pf.val x = -((φ (σ (p x)) : ℝ) : 𝕜) := by
          change ((φ (p x) - φ (σ (p x)) : ℝ) : 𝕜) = -((φ (σ (p x)) : ℝ) : 𝕜)
          simp [hφ_x]
        have hg₁_x : g₁.val x = -g₁.val (ρ x) := by
          have := g₁.property (ρ x)
          rw [hρ_inv x] at this
          exact this
        have hval : ((2 : 𝕜) • pf - g₁).val x =
            -(((2 * φ (σ (p x)) - 1 : ℝ) : 𝕜) + (1 - g₁.val (ρ x))) := by
          change (2 : 𝕜) * pf.val x - g₁.val x = _
          rw [hpf_x, hg₁_x]
          push_cast
          ring
        rw [hval, norm_neg]
        have h1 : ‖((2 * φ (σ (p x)) - 1 : ℝ) : 𝕜)‖ ≤ 1 := by
          rw [RCLike.norm_ofReal, abs_le]
          have hI := hφ_Icc (σ (p x))
          constructor <;> linarith [hI.1, hI.2]
        have h2 : ‖1 - g₁.val (ρ x)‖ < ε := by
          rw [norm_sub_rev]
          exact hρxU.1.1
        calc
          ‖((2 * φ (σ (p x)) - 1 : ℝ) : 𝕜) + (1 - g₁.val (ρ x))‖
              ≤ ‖((2 * φ (σ (p x)) - 1 : ℝ) : 𝕜)‖ + ‖1 - g₁.val (ρ x)‖ := norm_add_le _ _
          _ ≤ 1 + ε := by linarith
      · have hpf_x : pf.val x = 0 := by
          change ((φ (p x) - φ (σ (p x)) : ℝ) : 𝕜) = 0
          simp [hφ_zero hxV, hφ_zero hxσV]
        have hval : ((2 : 𝕜) • pf - g₁).val x = -g₁.val x := by
          change (2 : 𝕜) * pf.val x - g₁.val x = -g₁.val x
          rw [hpf_x]; ring
        rw [hval, norm_neg]
        calc
          ‖g₁.val x‖ ≤ ‖g₁‖ := ContinuousMap.norm_coe_le_norm g₁.val x
          _ = 1 := hg₁_norm
          _ ≤ 1 + ε := by linarith
  have h2_eq : ‖r ((2 : 𝕜) • pf)‖ = 2 := by
    rw [map_smul, norm_smul, hrf_norm, mul_one]
    have h2c : ((2 : ℝ) : 𝕜) = (2 : 𝕜) := by push_cast; rfl
    rw [← h2c, RCLike.norm_ofReal]
    norm_num
  have htri : 2 ≤ ‖r ((2 : 𝕜) • pf - g₁)‖ + ‖r g₁‖ := by
    rw [← h2_eq]
    have hsplit : r ((2 : 𝕜) • pf) = r ((2 : 𝕜) • pf - g₁) + r g₁ := by
      rw [← map_add, sub_add_cancel]
    rw [hsplit]
    exact norm_add_le _ _
  have hr_bd : ‖r ((2 : 𝕜) • pf - g₁)‖ ≤ 1 + ε := by
    calc
      ‖r ((2 : 𝕜) • pf - g₁)‖ ≤ ‖r‖ * ‖(2 : 𝕜) • pf - g₁‖ := r.le_opNorm _
      _ ≤ 1 * (1 + ε) := mul_le_mul hr hdiff_norm (norm_nonneg _) zero_le_one
      _ = 1 + ε := one_mul _
  linarith

private theorem w_main : ∀ (𝕜 : Type w) [RCLike 𝕜] (X : Type u) (K : Type v)
    [TopologicalSpace X] [TopologicalSpace K] [CompactSpace X] [T2Space X]
    [CompactSpace K] [T2Space K] (p : C(X, K)) (σ : C(K, K)) (ρ : C(X, X)),
    IsProjectiveCover p → Function.Involutive σ → (∀ x, σ x ≠ x) →
    Function.Involutive ρ → (∀ x, ρ x ≠ x) → ∀ h : ∀ x, p (ρ x) = σ (p x),
    ∀ (Z : Type z) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (r : odd 𝕜 ρ →L[𝕜] Z),
      ‖r‖ ≤ 1 → Isometry (fun f : odd 𝕜 σ ↦ r (pullback 𝕜 p σ ρ h f)) → Isometry r := by
  intro 𝕜 _ X K _ _ _ _ _ _ p σ ρ hp hσ_inv _ hρ_inv hρ_free h Z _ _ r hr hiso
  refine AddMonoidHomClass.isometry_of_norm r (fun g => ?_)
  apply le_antisymm
  · calc
      ‖r g‖ ≤ ‖r‖ * ‖g‖ := r.le_opNorm g
      _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg g)
      _ = ‖g‖ := one_mul _
  · exact norm_le_norm_apply p σ ρ hp hσ_inv hρ_inv hρ_free h r hr hiso g

end OMA.S_mo_114156

theorem OMA.solution : type_of% @OMA.S_mo_114156.main := OMA.S_mo_114156.w_main
