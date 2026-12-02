import OMAStatements.S_mo_356283
import Mathlib

namespace OMA.W259
open Filter MeasureTheory Topology

abbrev L2 : Type := lp (fun _ : ℕ => ℝ) 2

noncomputable def e (n : ℕ) : L2 := lp.single 2 n (1:ℝ)

theorem e_dist {n m : ℕ} (h : n ≠ m) : 1 ≤ dist (e n) (e m) := by
  rw [dist_eq_norm]
  have h1 := lp.norm_apply_le_norm (p := 2) (by norm_num) (e n - e m) n
  have h2 : (e n - e m) n = 1 := by
    simp [e, lp.single_apply, h]
  rw [h2] at h1
  simpa using h1

theorem sep : TopologicalSpace.SeparableSpace L2 := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hS : TopologicalSpace.IsSeparable (Set.range e) := (Set.countable_range e).isSeparable
  have h2 := (hS.span (R := ℝ)).closure
  refine h2.mono ?_
  intro f _
  have hs := lp.hasSum_single (p := 2) (by norm_num) f
  refine mem_closure_of_tendsto hs (Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun i _ => ?_
  have : lp.single 2 i (f i) = (f i) • e i := by
    rw [e, ← lp.single_smul]; simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem not_cpt (K : Set L2) (hK : IsCompact K) (h : ∀ n : ℕ, e (n+1) ∈ K) : False := by
  obtain ⟨a, -, φ, hφ, ht⟩ := hK.tendsto_subseq h
  have hev := (Metric.tendsto_atTop.mp ht) (1/2) (by norm_num)
  obtain ⟨N, hN⟩ := hev
  have h1 := hN N le_rfl
  have h2 := hN (N+1) (Nat.le_succ N)
  have hne : φ N + 1 ≠ φ (N+1) + 1 := by
    have h5 : φ N < φ (N+1) := hφ (Nat.lt_succ_self N)
    omega
  have h3 := e_dist hne
  have h4 := dist_triangle_right (e (φ N + 1)) (e (φ (N+1) + 1)) a
  simp only [Function.comp] at h1 h2
  linarith

noncomputable def W (n : ℕ) (_ : Fin n) (_ : Unit) : L2 := (1 / (n:ℝ)) • e n

theorem Wsum (n : ℕ) (hn : n ≠ 0) (ω : Unit) : ∑ j : Fin n, W n j ω = e n := by
  simp only [W, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  rw [mul_one_div_cancel this, one_smul]

theorem e_norm (n : ℕ) : ‖e n‖ = 1 := by
  rw [e, lp.norm_single (by norm_num)]; simp

theorem aux : type_of% @OMA.S_mo_356283.main := by
  intro h
  let _i1 : MeasurableSpace L2 := borel L2
  have _i2 : BorelSpace L2 := ⟨rfl⟩
  have key := @h L2 Unit _ _ _ sep _ _ _ (Measure.dirac ()) _ W
    (fun n j => measurable_const) (fun n j => by unfold W; exact integrable_const _)
    (fun n k d t u _ => rfl)
    ⟨1, by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [eventually_ne_atTop 0] with n hn
      simp [Wsum n hn, e_norm]⟩
    (1/2) (by norm_num)
  obtain ⟨K, hK, hKn⟩ := key
  refine not_cpt K hK fun n => ?_
  by_contra hc
  have h1 := hKn (n+1)
  have h2 : {ω : Unit | (∑ j : Fin (n+1), W (n+1) j ω) ∉ K} = Set.univ := by
    ext ω; simp [Wsum (n+1) (Nat.succ_ne_zero n), hc]
  rw [h2, measure_univ] at h1
  norm_num at h1

end OMA.W259

theorem OMA.solution : type_of% @OMA.S_mo_356283.main := OMA.W259.aux
