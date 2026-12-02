import OMAStatements.S_mo_50156
import Mathlib

open scoped BigOperators
open OMA.S_mo_50156
namespace OMA

private def probe (i : Fin 3) : Vec := fun j => if j = i then 2 else -1

private lemma attained (W : Submodule ℝ Vec) (x : Vec) :
    ∃ y ∈ testBall W, pairing x y = sSup (pairing x '' testBall W) := by
  have hc : IsCompact (testBall W) := by
    apply (isCompact_closedBall (0 : Vec) 1).of_isClosed_subset
    · apply W.closed_of_finiteDimensional.inter
      exact isClosed_le (f := fun y : Vec => ∑ j, |y j|) (g := fun _ => (1:ℝ)) (by fun_prop) continuous_const
    · intro y hy
      rw [Metric.mem_closedBall, dist_zero_right,
        pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
      intro i
      exact (Finset.single_le_sum (f := fun j => |y j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans hy.2
  obtain ⟨y, hy, hm⟩ := hc.exists_isMaxOn
    (show (testBall W).Nonempty from ⟨0, W.zero_mem, by simp⟩)
    (f := pairing x) (by
      unfold pairing
      fun_prop)
  have hbdd : BddAbove (pairing x '' testBall W) := by
    refine ⟨pairing x y, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    exact hm ha
  refine ⟨y, hy, le_antisymm (le_csSup hbdd ⟨y, hy, rfl⟩) ?_⟩
  refine csSup_le ⟨pairing x y, ⟨y, hy, rfl⟩⟩ ?_
  rintro z ⟨a, ha, rfl⟩
  exact hm ha

private lemma forced (W : Submodule ℝ Vec) (i : Fin 3)
    (h : ‖probe i‖ = sSup (pairing (probe i) '' testBall W)) :
    Pi.single i (1 : ℝ) ∈ W := by
  obtain ⟨y, ⟨hy, hb⟩, he⟩ := attained W (probe i)
  have hh := norm_le_pi_norm (probe i) i
  rw [h, ← he] at hh
  have ey : y = Pi.single i (1 : ℝ) := by
    simp only [Fin.sum_univ_three] at hb
    unfold pairing at hh
    fin_cases i <;>
      simp [probe, Fin.sum_univ_three, Real.norm_eq_abs] at hh ⊢
    · have h0 : y 0 ≤ |y 0| := le_abs_self _
      have h1 : -y 1 ≤ |y 1| := neg_le_abs _
      have h2 : -y 2 ≤ |y 2| := neg_le_abs _
      have hz : y 0 = 1 := by
        have hu : |y 0| ≤ 1 := by linarith [abs_nonneg (y 1), abs_nonneg (y 2)]
        have : y 0 ≥ 1 := by linarith
        have : y 0 ≤ 1 := le_trans h0 hu
        linarith
      have h1z : y 1 = 0 := by
        have ha : 0 ≤ |y 1| := abs_nonneg _
        have hb' : 0 ≤ |y 2| := abs_nonneg _
        linarith
      have h2z : y 2 = 0 := by
        have ha : 0 ≤ |y 1| := abs_nonneg _
        have hb' : 0 ≤ |y 2| := abs_nonneg _
        linarith
      ext j <;> fin_cases j <;> simp [Pi.single_apply, hz, h1z, h2z]
    · have h0 : -y 0 ≤ |y 0| := neg_le_abs _
      have h1 : y 1 ≤ |y 1| := le_abs_self _
      have h2 : -y 2 ≤ |y 2| := neg_le_abs _
      have hz : y 1 = 1 := by
        have hu : |y 1| ≤ 1 := by linarith [abs_nonneg (y 0), abs_nonneg (y 2)]
        have : y 1 ≥ 1 := by linarith
        have : y 1 ≤ 1 := le_trans h1 hu
        linarith
      have h0z : y 0 = 0 := by linarith [abs_nonneg (y 0), abs_nonneg (y 2)]
      have h2z : y 2 = 0 := by linarith [abs_nonneg (y 0), abs_nonneg (y 2)]
      ext j <;> fin_cases j <;> simp [Pi.single_apply, hz, h0z, h2z]
    · have h0 : -y 0 ≤ |y 0| := neg_le_abs _
      have h1 : -y 1 ≤ |y 1| := neg_le_abs _
      have h2 : y 2 ≤ |y 2| := le_abs_self _
      have hz : y 2 = 1 := by
        have hu : |y 2| ≤ 1 := by linarith [abs_nonneg (y 0), abs_nonneg (y 1)]
        have : y 2 ≥ 1 := by linarith
        have : y 2 ≤ 1 := le_trans h2 hu
        linarith
      have h0z : y 0 = 0 := by linarith [abs_nonneg (y 0), abs_nonneg (y 1)]
      have h1z : y 1 = 0 := by linarith [abs_nonneg (y 0), abs_nonneg (y 1)]
      ext j <;> fin_cases j <;> simp [Pi.single_apply, hz, h0z, h1z]
  rwa [← ey]

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50156.main) := by
  intro h
  let L : Vec →ₗ[ℝ] ℝ := (LinearMap.proj (0 : Fin 3) : Vec →ₗ[ℝ] ℝ) + (LinearMap.proj (1 : Fin 3) : Vec →ₗ[ℝ] ℝ) + (LinearMap.proj (2 : Fin 3) : Vec →ₗ[ℝ] ℝ)
  have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr (fun r => ⟨![r, 0, 0], by simp [L]⟩)
  have hd := L.finrank_range_add_finrank_ker
  rw [hr] at hd
  simp [Vec] at hd
  obtain ⟨W, hw, he⟩ := h L.ker (by change Module.finrank ℝ L.ker = 2; lia)
  have hs (i : Fin 3) : Pi.single i (1 : ℝ) ∈ W := by
    apply forced W i (he _ ?_)
    fin_cases i <;> simp [LinearMap.mem_ker, L, probe] <;> norm_num
  have ht : W = ⊤ := by
    apply top_unique
    intro x _
    have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply, Finset.sum_apply]
    rw [hx]
    exact W.sum_mem (fun i _ => W.smul_mem _ (hs i))
  subst W
  norm_num [Vec] at hw
