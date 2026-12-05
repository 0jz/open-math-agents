import OMAStatements.S_mo_105792

open Filter
open scoped Topology InnerProductSpace BigOperators

namespace MO105792

noncomputable abbrev H := lp (fun _ : ℕ ⊕ ℕ => ℂ) 2

noncomputable def e (i : ℕ ⊕ ℕ) : H := lp.single 2 i 1

lemma weak_iff {u : ℕ → H} {x : H} :
    Tendsto (fun n => toWeakSpace ℂ H (u n)) atTop (𝓝 (toWeakSpace ℂ H x)) ↔
    ∀ l : H →L[ℂ] ℂ, Tendsto (fun n => l (u n)) atTop (𝓝 (l x)) := by
  let B := (topDualPairing ℂ H).flip
  have hB : Function.Injective B := by
    intro a b h
    apply lp.ext
    funext i
    exact LinearMap.congr_fun h (lp.evalCLM ℂ (fun _ : ℕ ⊕ ℕ => ℂ) 2 i)
  exact WeakBilin.tendsto_iff_forall_eval_tendsto B hB

lemma weak_bound {u : ℕ → H} {x : H}
    (h : Tendsto (fun n => toWeakSpace ℂ H (u n)) atTop (𝓝 (toWeakSpace ℂ H x))) :
    ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M := by
  let g := fun n => innerSL ℂ (u n)
  have hg (z : H) : ∃ C : ℝ, ∀ n, ‖g n z‖ ≤ C := by
    have ht := weak_iff.mp h (innerSL ℂ z)
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ ht)
    refine ⟨C, fun n => ?_⟩
    change ‖⟪u n, z⟫_ℂ‖ ≤ C
    rw [norm_inner_symm (𝕜 := ℂ) (u n) z]
    exact hC _ (Set.mem_range_self n)
  obtain ⟨C, hC⟩ := banach_steinhaus hg
  exact ⟨C, fun n => by simpa [g] using hC n⟩

@[simp] lemma inner_e (i : ℕ ⊕ ℕ) (x : H) : ⟪e i, x⟫_ℂ = x i := by
  rw [e, lp.inner_single_left]
  simp [RCLike.inner_apply]

@[simp] lemma e_inner (i : ℕ ⊕ ℕ) (x : H) : ⟪x, e i⟫_ℂ = star (x i) := by
  rw [e, lp.inner_single_right]
  simp [RCLike.inner_apply]

@[simp] lemma e_coord (i j : ℕ ⊕ ℕ) : e i j = if j = i then 1 else 0 := by
  simp [e, lp.single_apply, Pi.single_apply]

@[simp] lemma e_norm (i : ℕ ⊕ ℕ) : ‖e i‖ = 1 := by
  simp [e, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]

lemma coord_limit {u : ℕ → H} {x : H}
    (h : Tendsto (fun n => toWeakSpace ℂ H (u n)) atTop (𝓝 (toWeakSpace ℂ H x)))
    (i : ℕ ⊕ ℕ) : Tendsto (fun n => u n i) atTop (𝓝 (x i)) := by
  simpa using (weak_iff.mp h (innerSL ℂ (e i)))

lemma coord_zero (x : H) : Tendsto (fun n : ℕ => ‖x (Sum.inr n)‖) atTop (𝓝 0) := by
  have hs : Summable (fun n : ℕ => ‖x (Sum.inr n)‖ ^ (2 : ℕ)) := by
    have ht := ((lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)).comp_injective Sum.inr_injective
    simpa [Real.rpow_two, Function.comp_def] using ht
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.tendsto_atTop_zero (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hh := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  nlinarith [norm_nonneg (x (Sum.inr n))]

lemma moving {a : ℕ → ℂ} (ha : ∃ M : ℝ, ∀ n, ‖a n‖ ≤ M) :
    Tendsto (fun n => toWeakSpace ℂ H (a n • e (Sum.inr n))) atTop (𝓝 (toWeakSpace ℂ H 0)) := by
  apply weak_iff.mpr
  intro l
  let z := (InnerProductSpace.toDual ℂ H).symm l
  have hl (u : H) : l u = ⟪z, u⟫_ℂ := (InnerProductSpace.toDual_symm_apply).symm
  obtain ⟨M, hM⟩ := ha
  rw [map_zero]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun n => M * ‖z (Sum.inr n)‖) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (coord_zero z)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [hl, inner_smul_right, e_inner, norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _)

noncomputable def w (k : ℕ) : ℂ := (2 : ℂ) ^ k * (k : ℂ)

def idx (n : ℕ) : ℕ := (Nat.unpair n).1

@[simp] lemma idx_pair (k m : ℕ) : idx (Nat.pair k m) = k := by simp [idx]

lemma pair_limit (k : ℕ) : Tendsto (Nat.pair k) atTop atTop :=
  tendsto_atTop_mono (fun m => Nat.right_le_pair k m) tendsto_id

noncomputable def op (n : ℕ) : H →ₗ[ℂ] H :=
  w (idx n) • (InnerProductSpace.rankOne ℂ (e (Sum.inr n)) (e (Sum.inl (idx n))) +
    InnerProductSpace.rankOne ℂ (e (Sum.inl (idx n))) (e (Sum.inr n))).toLinearMap

lemma op_apply (n : ℕ) (x : H) : op n x =
    (w (idx n) * x (Sum.inl (idx n))) • e (Sum.inr n) +
    (w (idx n) * x (Sum.inr n)) • e (Sum.inl (idx n)) := by
  simp [op, InnerProductSpace.rankOne_apply, smul_add, smul_smul]

lemma op_coord (n : ℕ) (x : H) (i : ℕ ⊕ ℕ) : op n x i =
    (w (idx n) * x (Sum.inl (idx n))) * e (Sum.inr n) i +
    (w (idx n) * x (Sum.inr n)) * e (Sum.inl (idx n)) i := by
  rw [op_apply]
  rfl

noncomputable def A (n : ℕ) : H →ₗ.[ℂ] H := (op n).toPMap ⊤

lemma A_graph (n : ℕ) (x y : H) : (x, y) ∈ (A n).graph ↔ op n x = y := by
  rw [LinearPMap.mem_graph_iff]
  change (∃ z : (⊤ : Submodule ℂ H), (z : H) = x ∧ op n (z : H) = y) ↔ _
  constructor
  · rintro ⟨z, rfl, h⟩
    exact h
  · intro h
    exact ⟨⟨x, Submodule.mem_top⟩, rfl, h⟩

lemma A_good (n : ℕ) : Dense ((A n).domain : Set H) ∧ (A n).IsFormalAdjoint (A n) := by
  constructor
  · change Dense (Set.univ : Set H)
    exact dense_univ
  · intro x y
    change ⟪op n (x : H), (y : H)⟫_ℂ = ⟪(x : H), op n (y : H)⟫_ℂ
    simp [op_apply, w]
    ring

noncomputable def D : Submodule ℂ H where
  carrier := {x | ∃ M : ℝ, ∀ k : ℕ, ‖w k * x (Sum.inl k)‖ ≤ M}
  zero_mem' := by
    exact ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨C, hC⟩ ⟨M, hM⟩
    exact ⟨C + M, fun k => by
      simp only [lp.coeFn_add, Pi.add_apply, mul_add]
      exact (norm_add_le _ _).trans (add_le_add (hC k) (hM k))⟩
  smul_mem' := by
    rintro a x ⟨M, hM⟩
    refine ⟨‖a‖ * M, fun k => ?_⟩
    change ‖w k * (a * x (Sum.inl k))‖ ≤ ‖a‖ * M
    rw [mul_left_comm, norm_mul]
    exact mul_le_mul_of_nonneg_left (hM k) (norm_nonneg a)

noncomputable def T : H →ₗ.[ℂ] H := (0 : H →ₗ[ℂ] H).toPMap D

lemma T_graph (x y : H) : (x, y) ∈ T.graph ↔ x ∈ D ∧ y = 0 := by
  rw [LinearPMap.mem_graph_iff]
  change (∃ z : D, (z : H) = x ∧ (0 : H) = y) ↔ _
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact ⟨z.property, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨x, h⟩, rfl, rfl⟩

lemma limit_graph : OMA.S_mo_105792.weakGraphLimit A = (T.graph : Set (H × H)) := by
  ext ⟨x, y⟩
  change (x, y) ∈ OMA.S_mo_105792.weakGraphLimit A ↔ (x, y) ∈ T.graph
  rw [T_graph]
  constructor
  · rintro ⟨q, hq, hx, hy⟩
    have he (n : ℕ) : op n (q n).1 = (q n).2 := (A_graph n _ _).mp (hq n)
    have hr (n : ℕ) : (q n).2 (Sum.inr n) = w (idx n) * (q n).1 (Sum.inl (idx n)) := by
      rw [← he n, op_coord]
      simp
    obtain ⟨M, hM⟩ := weak_bound hy
    constructor
    · refine ⟨M, fun k => ?_⟩
      have ht := (coord_limit hx (Sum.inl k)).comp (pair_limit k)
      have ht' : Tendsto (fun m => ‖w k * (q (Nat.pair k m)).1 (Sum.inl k)‖) atTop
          (𝓝 ‖w k * x (Sum.inl k)‖) := (tendsto_const_nhds.mul ht).norm
      refine le_of_tendsto ht' (Eventually.of_forall fun m => ?_)
      have hh := (lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0)
        (q (Nat.pair k m)).2 (Sum.inr (Nat.pair k m))).trans (hM (Nat.pair k m))
      simpa only [hr, idx_pair] using hh
    · apply lp.ext
      funext i
      change y i = 0
      cases i with
      | inl k =>
        have ht := (coord_limit hy (Sum.inl k)).comp (pair_limit (k + 1))
        have hz (m : ℕ) : (q (Nat.pair (k + 1) m)).2 (Sum.inl k) = 0 := by
          rw [← he, op_coord]
          simp
        exact tendsto_nhds_unique ht (by simp [Function.comp_def, hz])
      | inr k =>
        have hz : ∀ᶠ n : ℕ in atTop, (q n).2 (Sum.inr k) = 0 := by
          filter_upwards [eventually_gt_atTop k] with n hn
          rw [← he, op_coord]
          simp [ne_of_lt hn]
        exact tendsto_nhds_unique (coord_limit hy (Sum.inr k))
          (tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm))
  · rintro ⟨hx, rfl⟩
    let u : ℕ → H := fun n => x - x (Sum.inr n) • e (Sum.inr n)
    have huc (n : ℕ) (i : ℕ ⊕ ℕ) : u n i = x i - x (Sum.inr n) * e (Sum.inr n) i := rfl
    have hu (n : ℕ) : op n (u n) = (w (idx n) * x (Sum.inl (idx n))) • e (Sum.inr n) := by
      rw [op_apply, huc, huc]
      simp
    refine ⟨fun n => (u n, op n (u n)), fun n => (A_graph n _ _).mpr rfl, ?_, ?_⟩
    · apply weak_iff.mpr
      intro l
      have ht := weak_iff.mp (moving (a := fun n => x (Sum.inr n))
        ⟨‖x‖, fun n => lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) x _⟩) l
      simpa [u] using (tendsto_const_nhds.sub ht : Tendsto (fun n => l x - l (x (Sum.inr n) • e (Sum.inr n))) atTop (𝓝 (l x - l 0)))
    · simp only [hu]
      obtain ⟨M, hM⟩ := hx
      exact moving ⟨M, fun n => hM (idx n)⟩

noncomputable def g (k : ℕ) : H := ((1 / 2 : ℂ) ^ k) • e (Sum.inl k)

lemma g_mem (k : ℕ) : g k ∈ D := by
  refine ⟨‖w k * (1 / 2 : ℂ) ^ k‖, fun j => ?_⟩
  by_cases h : j = k
  · subst j
    simp [g, lp.coeFn_smul]
  · simp [g, lp.coeFn_smul, h]

lemma g_summable : Summable g := by
  apply Summable.of_norm
  have hh : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num [norm_div, Complex.norm_natCast]
  simpa [g, norm_smul, norm_pow] using (summable_geometric_of_lt_one (norm_nonneg _) hh)

lemma T_not_closed : ¬ T.IsClosed := by
  intro hc
  let x := ∑' k, g k
  have ht : Tendsto (fun m : ℕ => ((∑ k ∈ Finset.range m, g k), (0 : H))) atTop (𝓝 (x, 0)) :=
    g_summable.hasSum.tendsto_sum_nat.prodMk_nhds tendsto_const_nhds
  have hm : (x, (0 : H)) ∈ T.graph := hc.mem_of_tendsto ht (Eventually.of_forall fun m =>
    (T_graph _ _).mpr ⟨D.sum_mem (fun k _ => g_mem k), rfl⟩)
  obtain ⟨M, hM⟩ := ((T_graph _ _).mp hm).1
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have hcoord : x (Sum.inl k) = (1 / 2 : ℂ) ^ k := by
    let l := innerSL ℂ (e (Sum.inl k))
    have he (z : H) : l z = z (Sum.inl k) := by simp [l]
    rw [← he, show x = ∑' j, g j from rfl, l.map_tsum g_summable, tsum_eq_single k]
    · simp [he, g, lp.coeFn_smul]
    · intro j hj
      simp [he, g, lp.coeFn_smul, Ne.symm hj]
  have hw : w k * (1 / 2 : ℂ) ^ k = (k : ℂ) := by
    calc
      _ = ((2 : ℂ) * (1 / 2)) ^ k * (k : ℂ) := by unfold w; rw [mul_pow]; ring
      _ = _ := by norm_num
  have hh := hM k
  rw [hcoord, hw, Complex.norm_natCast] at hh
  exact (not_lt_of_ge hh) hk

end MO105792

theorem OMA.solution : type_of% @OMA.S_mo_105792.main := by
  exact ⟨MO105792.H, inferInstance, inferInstance, inferInstance, MO105792.A,
    MO105792.A_good, MO105792.T, MO105792.limit_graph, MO105792.T_not_closed⟩
