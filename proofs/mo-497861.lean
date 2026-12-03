import OMAStatements.S_mo_497861
import Mathlib

namespace OMA.W253

open Filter Topology BoundedContinuousFunction OMA.S_mo_497861

noncomputable def sB (n : ℕ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun k => if k ≤ n then (1 : ℝ) else 0) 1
    (by intro k; split_ifs <;> simp)

theorem sB_apply (n k : ℕ) : sB n k = if k ≤ n then 1 else 0 := rfl

noncomputable def csum (a : ℕ → ℝ) (k n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, a i * (if k ≤ i then 1 else 0)

theorem keyL (a z : ℕ → ℝ) (h : ∀ k, Tendsto (csum a k) atTop (𝓝 (z k))) :
    ∀ k, a k = z k - z (k + 1) := by
  intro k
  have hd : Tendsto (fun n => csum a k n - csum a (k + 1) n) atTop (𝓝 (z k - z (k + 1))) :=
    (h k).sub (h (k + 1))
  have he : (fun n => csum a k n - csum a (k + 1) n) =ᶠ[atTop] fun _ => a k := by
    filter_upwards [eventually_gt_atTop k] with n hn
    unfold csum
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      by_cases h1 : k ≤ i
      · have h2 : k + 1 ≤ i := by omega
        simp [h1, h2]
      · have h2 : ¬ k + 1 ≤ i := by omega
        simp [h1, h2]
    · intro hk
      exact absurd (Finset.mem_range.2 hn) hk
  exact tendsto_nhds_unique tendsto_const_nhds (hd.congr' he)

theorem coordSum (a : ℕ → ℝ) (n k : ℕ) :
    (∑ i ∈ Finset.range n, a i • sB i) k = csum a k n := by
  induction n with
  | zero => simp [csum]
  | succ n ih =>
    unfold csum at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    simp [sB_apply]

theorem csum_tele (y : ℕ → ℝ) (n k : ℕ) :
    csum (fun i => y i - y (i + 1)) k n = if k < n then y k - y n else 0 := by
  induction n with
  | zero => simp [csum]
  | succ n ih =>
    unfold csum at ih ⊢
    rw [Finset.sum_range_succ, ih]
    rcases lt_trichotomy k n with h | h | h
    · have h1 : k < n + 1 := by omega
      have h2 : k ≤ n := by omega
      simp [h, h1, h2]
    · subst h
      simp
    · have h1 : ¬ k < n + 1 := by omega
      have h2 : ¬ k ≤ n := by omega
      have h3 : ¬ k < n := by omega
      simp [h1, h2, h3]

theorem span_c0 (y : ℕ →ᵇ ℝ)
    (hy : y ∈ (Submodule.span ℝ (Set.range sB)).topologicalClosure) :
    Tendsto (fun k => y k) atTop (𝓝 0) := by
  let Z : Submodule ℝ (ℕ →ᵇ ℝ) :=
    { carrier := {y | Tendsto (fun k => y k) atTop (𝓝 0)}
      zero_mem' := by
        show Tendsto (fun k => (0 : ℕ →ᵇ ℝ) k) atTop (𝓝 0)
        simp
      add_mem' := by
        intro u v hu hv
        have := Tendsto.add hu hv
        simpa using this
      smul_mem' := by
        intro c u hu
        have := Tendsto.const_mul c hu
        simpa using this }
  have hZ : IsClosed (Z : Set (ℕ →ᵇ ℝ)) := by
    rw [← closure_subset_iff_isClosed]
    intro w hw
    show Tendsto (fun k => w k) atTop (𝓝 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hw (ε / 2) (by positivity)
    have hz' : Tendsto (fun k => z k) atTop (𝓝 0) := hz
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hz' (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 : dist (w n) (z n) ≤ dist w z := BoundedContinuousFunction.dist_coe_le_dist n
    calc dist (w n) 0 ≤ dist (w n) (z n) + dist (z n) 0 := dist_triangle _ _ _
      _ < ε := by linarith
  have hle : Submodule.span ℝ (Set.range sB) ≤ Z := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    show Tendsto (fun k => sB n k) atTop (𝓝 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop n] with k hk
    have : ¬ k ≤ n := by omega
    simp [sB_apply, this]
  exact Submodule.topologicalClosure_minimal _ hle hZ hy

theorem basic : IsBasicSeq ℝ sB := by
  intro y hy
  have hy0 := span_c0 y hy
  have huniq : ∀ a : ℕ → ℝ,
      Tendsto (fun n => ∑ i ∈ Finset.range n, a i • sB i) atTop (𝓝 y) →
      ∀ k, a k = y k - y (k + 1) := by
    intro a ha
    apply keyL a (fun k => y k)
    intro k
    have h1 : Tendsto (fun n => (∑ i ∈ Finset.range n, a i • sB i) k) atTop (𝓝 (y k)) :=
      ((BoundedContinuousFunction.evalCLM ℝ k).continuous.tendsto y).comp ha
    simpa [coordSum] using h1
  refine ⟨fun i => y i - y (i + 1), ?_, fun a ha => funext (huniq a ha)⟩
  beta_reduce
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy0 (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity)).2 ?_)
    (show ε / 2 < ε by linarith)
  intro k
  rw [coordSum, csum_tele]
  by_cases hk : k < n
  · rw [if_pos hk]
    have := hN n hn
    rw [Real.dist_eq] at this ⊢
    rw [sub_zero] at this
    have e : y k - y n - y k = -(y n) := by ring
    rw [e, abs_neg]
    exact this.le
  · rw [if_neg hk]
    have := hN k (by omega)
    rw [Real.dist_eq] at this ⊢
    rw [sub_zero] at this
    rw [zero_sub, abs_neg]
    exact this.le

theorem ballMem {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (G : StrongDual ℝ E)
    (h : ‖G‖ ≤ 1) :
    StrongDual.toWeakDual G ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1 := by
  show G ∈ Metric.closedBall 0 1
  simpa using h

section gen

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable def phi (s : ℕ → X) (n : ℕ) : WeakDual ℝ (StrongDual ℝ X) :=
  StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℝ X (s n))

theorem phi_ev (s : ℕ → X) (e : ℕ → StrongDual ℝ X)
    (he : ∀ n k, e k (s n) = if k ≤ n then 1 else 0) (n k : ℕ) :
    phi s n (e k) = if k ≤ n then 1 else 0 := he n k

theorem phiSum (s : ℕ → X) (e : ℕ → StrongDual ℝ X)
    (he : ∀ n k, e k (s n) = if k ≤ n then 1 else 0) (a : ℕ → ℝ) (n k : ℕ) :
    (∑ i ∈ Finset.range n, a i • phi s i) (e k) = csum a k n := by
  induction n with
  | zero => simp only [csum, Finset.range_zero, Finset.sum_empty]; rfl
  | succ n ih =>
    unfold csum at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih, ← phi_ev s e he n k]
    rfl

theorem notWS (s : ℕ → X) (e : ℕ → StrongDual ℝ X)
    (he : ∀ n k, e k (s n) = if k ≤ n then 1 else 0) (hs : ∀ n, ‖s n‖ ≤ 1) :
    ¬ IsWeakStarBasicSeq ℝ (phi s) := by
  intro H
  have hK := WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := StrongDual ℝ X) 0 1
  obtain ⟨F, -, hF⟩ := hK.exists_clusterPt (f := Filter.map (phi s) atTop) (by
    rw [Filter.le_principal_iff, Filter.mem_map]
    refine Filter.Eventually.of_forall (fun n => ?_)
    have hn := (NormedSpace.double_dual_bound ℝ _ (s n)).trans (hs n)
    exact ballMem (E := StrongDual ℝ X) (NormedSpace.inclusionInDoubleDual ℝ X (s n)) hn)
  have hFcl : F ∈ closure (Submodule.span ℝ (Set.range (phi s)) :
      Set (WeakDual ℝ (StrongDual ℝ X))) := by
    rw [mem_closure_iff_clusterPt]
    apply hF.mono
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall (fun n => Submodule.subset_span ⟨n, rfl⟩)
  have hF1 : ∀ k, F (e k) = 1 := by
    intro k
    have hc := (WeakDual.eval_continuous (𝕜 := ℝ) (E := StrongDual ℝ X) (e k))
    have ht : Tendsto (fun G : WeakDual ℝ (StrongDual ℝ X) => G (e k))
        (Filter.map (phi s) atTop) (𝓝 1) := by
      rw [Filter.tendsto_map'_iff]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with n hn
      simp [phi_ev s e he, hn]
    have hcl := hF.map hc.continuousAt ht
    exact eq_of_nhds_neBot hcl
  obtain ⟨a, ha, -⟩ := H F hFcl
  have hcs : ∀ k, Tendsto (csum a k) atTop (𝓝 1) := by
    intro k
    have h1 := ((WeakDual.eval_continuous (𝕜 := ℝ) (E := StrongDual ℝ X) (e k)).tendsto F).comp ha
    rw [hF1 k] at h1
    refine h1.congr (fun n => ?_)
    exact phiSum s e he a n k
  have ha0 := keyL a (fun _ => 1) hcs
  have hz : csum a 0 = fun _ => 0 := by
    funext n
    unfold csum
    apply Finset.sum_eq_zero
    intro i _
    rw [ha0 i]
    simp
  have h0 := hcs 0
  rw [hz] at h0
  have := tendsto_nhds_unique h0 tendsto_const_nhds
  norm_num at this

end gen

theorem sB_norm (n : ℕ) : ‖sB n‖ ≤ 1 := by
  rw [BoundedContinuousFunction.norm_le zero_le_one]
  intro k
  rw [sB_apply]
  split_ifs <;> simp

end OMA.W253

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497861.main) :=
  fun h => OMA.W253.notWS OMA.W253.sB (fun k => BoundedContinuousFunction.evalCLM ℝ k)
    (fun n k => OMA.W253.sB_apply n k) OMA.W253.sB_norm
    (h ℝ (BoundedContinuousFunction ℕ ℝ) OMA.W253.sB OMA.W253.basic)
