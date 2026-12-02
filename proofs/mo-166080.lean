import OMAStatements.S_mo_166080
import Mathlib

namespace OMA.W266B
open OMA.S_mo_166080
open scoped ENNReal
open Filter Topology

theorem S_add (n : ℕ) (f g : X → ℝ) (x : X) : S n (f + g) x = S n f x + S n g x := by
  simp [S, Finset.sum_add_distrib]

theorem S_smul (n : ℕ) (c : ℝ) (f : X → ℝ) (x : X) : S n (c • f) x = c * S n f x := by
  simp [S, Finset.mul_sum]

theorem le_var (f : X → ℝ) (n : ℕ) (x y : X) (h : close n x y) :
    ‖S n f x - S n f y‖ₑ ≤ var f :=
  le_iSup_of_le n (le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le h le_rfl)))

theorem var_add (f g : X → ℝ) : var (f + g) ≤ var f + var g := by
  refine iSup_le fun n => iSup_le fun x => iSup_le fun y => iSup_le fun h => ?_
  rw [S_add, S_add]
  calc ‖S n f x + S n g x - (S n f y + S n g y)‖ₑ
        = ‖(S n f x - S n f y) + (S n g x - S n g y)‖ₑ := by congr 1; ring
    _ ≤ ‖S n f x - S n f y‖ₑ + ‖S n g x - S n g y‖ₑ := enorm_add_le _ _
    _ ≤ var f + var g := add_le_add (le_var f n x y h) (le_var g n x y h)

theorem var_smul (c : ℝ) (f : X → ℝ) : var (c • f) = ‖c‖ₑ * var f := by
  simp only [var, S_smul, ← mul_sub, enorm_mul, ENNReal.mul_iSup]

theorem var_sub (f g : X → ℝ) : var (f - g) ≤ var f + var g := by
  have : f - g = f + (-1 : ℝ) • g := by
    funext x; simp [sub_eq_add_neg]
  rw [this]
  refine (var_add _ _).trans ?_
  rw [var_smul]
  simp

theorem supE_add (f g : X → ℝ) : supE (f + g) ≤ supE f + supE g :=
  iSup_le fun x => (enorm_add_le _ _).trans
    (add_le_add (le_iSup (fun x => ‖f x‖ₑ) x) (le_iSup (fun x => ‖g x‖ₑ) x))

theorem supE_smul (c : ℝ) (f : X → ℝ) : supE (c • f) = ‖c‖ₑ * supE f := by
  simp only [supE, Pi.smul_apply, smul_eq_mul, enorm_mul, ENNReal.mul_iSup]

theorem supE_lt_top (f : X → ℝ) (hf : Continuous f) : supE f < ⊤ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have : supE f ≤ ENNReal.ofReal C := by
    refine iSup_le fun x => ?_
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (by simpa using hC x (Set.mem_univ _))
  exact lt_of_le_of_lt this ENNReal.ofReal_lt_top

theorem abs_lt_of {r δ : ℝ} (h : ‖r‖ₑ < ENNReal.ofReal δ) : |r| < δ := by
  rw [Real.enorm_eq_ofReal_abs] at h
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).1 h

theorem supE_le_bow (g : X → ℝ) (x : X) : ‖g x‖ₑ ≤ bowNorm g := by
  unfold bowNorm
  refine le_trans ?_ le_self_add
  refine (le_iSup (fun x => ‖g x‖ₑ) x).trans ?_
  show supE g ≤ 2 * supE g
  calc supE g = 1 * supE g := (one_mul _).symm
    _ ≤ 2 * supE g := by gcongr; norm_num

theorem var_le_bow (g : X → ℝ) : var g ≤ bowNorm g := le_add_self

theorem complete (u : ℕ → X → ℝ) (hu0 : ∀ k, u k ∈ Bow)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ m ≥ K,
        bowNorm (u k - u m) < ENNReal.ofReal ε) :
    ∃ f ∈ Bow, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
        bowNorm (u k - f) < ENNReal.ofReal ε := by
  have hc : ∀ x, CauchySeq (fun k => u k x) := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨K, hK⟩ := hu ε hε
    refine ⟨K, fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact abs_lt_of (lt_of_le_of_lt (supE_le_bow _ x) (hK n hn K le_rfl))
  let f : X → ℝ := fun x => limUnder atTop (fun k => u k x)
  have hx : ∀ x, Tendsto (fun k => u k x) atTop (𝓝 (f x)) := fun x => (hc x).tendsto_limUnder
  -- uniform bounds
  have key : ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k ≥ K,
      (∀ x, |u k x - f x| ≤ δ) ∧
      (∀ n x y, close n x y → |S n (u k - f) x - S n (u k - f) y| ≤ δ) := by
    intro δ hδ
    obtain ⟨K, hK⟩ := hu δ hδ
    refine ⟨K, fun k hk => ⟨fun x => ?_, fun n x y hxy => ?_⟩⟩
    · have ht : Tendsto (fun m => |u k x - u m x|) atTop (𝓝 (|u k x - f x|)) :=
        (tendsto_const_nhds.sub (hx x)).abs
      refine le_of_tendsto ht (eventually_atTop.2 ⟨K, fun m hm => ?_⟩)
      exact (abs_lt_of (lt_of_le_of_lt (supE_le_bow _ x) (hK k hk m hm))).le
    · have ht : Tendsto (fun m => |S n (u k - u m) x - S n (u k - u m) y|) atTop
          (𝓝 (|S n (u k - f) x - S n (u k - f) y|)) := by
        refine Tendsto.abs (Tendsto.sub ?_ ?_)
        · simp only [S, Pi.sub_apply]
          exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.sub (hx _)
        · simp only [S, Pi.sub_apply]
          exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.sub (hx _)
      refine le_of_tendsto ht (eventually_atTop.2 ⟨K, fun m hm => ?_⟩)
      exact (abs_lt_of (lt_of_le_of_lt ((le_var _ n x y hxy).trans (var_le_bow _))
        (hK k hk m hm))).le
  have bound : ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k ≥ K,
      bowNorm (u k - f) ≤ ENNReal.ofReal (3 * δ) := by
    intro δ hδ
    obtain ⟨K, hK⟩ := key δ hδ
    refine ⟨K, fun k hk => ?_⟩
    have h1 : supE (u k - f) ≤ ENNReal.ofReal δ := by
      refine iSup_le fun x => ?_
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hK k hk).1 x)
    have h2 : var (u k - f) ≤ ENNReal.ofReal δ := by
      refine iSup_le fun n => iSup_le fun x => iSup_le fun y => iSup_le fun h => ?_
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hK k hk).2 n x y h)
    calc bowNorm (u k - f) ≤ 2 * ENNReal.ofReal δ + ENNReal.ofReal δ := by
          unfold bowNorm; gcongr
      _ = ENNReal.ofReal (3 * δ) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · have hU : TendstoUniformly u f atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := key (ε / 2) (by positivity)
      refine eventually_atTop.2 ⟨K, fun k hk x => ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      exact lt_of_le_of_lt ((hK k hk).1 x) (by linarith)
    exact hU.continuous (Frequently.of_forall fun k => (hu0 k).1)
  · obtain ⟨K, hK⟩ := bound 1 one_pos
    have e : f = u K - (u K - f) := by funext x; simp
    rw [e]
    refine lt_of_le_of_lt (var_sub _ _) (ENNReal.add_lt_top.2 ⟨(hu0 K).2, ?_⟩)
    exact lt_of_le_of_lt ((var_le_bow _).trans (hK K le_rfl)) ENNReal.ofReal_lt_top
  · intro ε hε
    obtain ⟨K, hK⟩ := bound (ε / 4) (by positivity)
    refine ⟨K, fun k hk => lt_of_le_of_lt (hK k hk) ?_⟩
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)

end OMA.W266B

open OMA.S_mo_166080 in
theorem OMA.solution : type_of% @OMA.S_mo_166080.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, OMA.W266B.complete⟩
  · refine ⟨continuous_const, ?_⟩
    have : var (0 : OMA.S_mo_166080.X → ℝ) = 0 := by simp [var, S]
    rw [this]; exact ENNReal.zero_lt_top
  · intro f hf g hg
    exact ⟨hf.1.add hg.1, lt_of_le_of_lt (OMA.W266B.var_add f g)
      (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩
  · intro c f hf
    refine ⟨hf.1.const_smul c, ?_⟩
    rw [OMA.W266B.var_smul]
    exact ENNReal.mul_lt_top enorm_lt_top hf.2
  · intro f hf
    unfold bowNorm
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num)
      (OMA.W266B.supE_lt_top f hf.1), hf.2⟩
  · intro f g
    unfold bowNorm
    calc 2 * supE (f + g) + var (f + g) ≤ 2 * (supE f + supE g) + (var f + var g) := by
          gcongr
          · exact OMA.W266B.supE_add f g
          · exact OMA.W266B.var_add f g
      _ = 2 * supE f + var f + (2 * supE g + var g) := by ring
  · intro c f
    unfold bowNorm
    rw [OMA.W266B.supE_smul, OMA.W266B.var_smul]
    ring
  · intro f hf
    unfold bowNorm at hf
    have h1 : 2 * supE f = 0 := (add_eq_zero.1 hf).1
    have h2 : supE f = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · norm_num at h
      · exact h
    funext x
    have h3 : ‖f x‖ₑ = 0 := le_antisymm ((le_iSup (fun x => ‖f x‖ₑ) x).trans h2.le) bot_le
    simpa using h3
