import OMAStatements.S_mo_207449
import Mathlib

namespace OMA.W232
open MeasureTheory Set

noncomputable def tm : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | (k + 1) => fun x => if x ≤ 1 / 2 then tm k (2 * x) else -(tm k (2 * x - 1))

lemma tm_meas : ∀ k, Measurable (tm k)
  | 0 => measurable_const
  | (k + 1) => by
    unfold tm
    exact Measurable.ite (measurableSet_le measurable_id measurable_const)
      ((tm_meas k).comp (measurable_const.mul measurable_id))
      (((tm_meas k).comp ((measurable_const.mul measurable_id).sub measurable_const)).neg)

lemma tm_abs : ∀ k x, tm k x = 1 ∨ tm k x = -1
  | 0, _ => Or.inl rfl
  | (k + 1), x => by
    unfold tm
    by_cases h : x ≤ 1 / 2
    · simp only [h, if_true]; exact tm_abs k _
    · simp only [h, if_false]
      rcases tm_abs k (2 * x - 1) with h' | h'
      · right; rw [h']
      · left; rw [h']; norm_num

lemma bdd_int {φ g : ℝ → ℝ} (hφ : Continuous φ) (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1)
    (a b : ℝ) : IntervalIntegrable (fun y => φ y * g y) volume a b := by
  have h1 : IntervalIntegrable φ volume a b := hφ.intervalIntegrable a b
  rw [intervalIntegrable_iff] at h1 ⊢
  exact h1.mul_bdd (c := 1) hg.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs]; exact hb x))

lemma tm_le (k : ℕ) (x : ℝ) : |tm k x| ≤ 1 := by
  rcases tm_abs k x with h | h <;> rw [h] <;> norm_num

lemma tm_int {φ : ℝ → ℝ} (hφ : Continuous φ) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun y => φ y * tm k y) volume a b :=
  bdd_int hφ (tm_meas k) (tm_le k) a b

lemma binom (i : ℕ) (y t : ℝ) : ((y + 1) / 2) ^ i * t - (y / 2) ^ i * t =
    ∑ j ∈ Finset.range i, ((i.choose j : ℝ) / 2 ^ i) * (y ^ j * t) := by
  have e : (y + 1) ^ i = ∑ j ∈ Finset.range i, (i.choose j : ℝ) * y ^ j + y ^ i := by
    rw [add_pow, Finset.sum_range_succ]
    simp [mul_comm]
  have e2 : ∑ j ∈ Finset.range i, ((i.choose j : ℝ) / 2 ^ i) * (y ^ j * t) =
      (∑ j ∈ Finset.range i, (i.choose j : ℝ) * y ^ j) / 2 ^ i * t := by
    rw [Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intros; ring
  rw [e2, div_pow, div_pow, e]
  ring

lemma tm_mom : ∀ k i : ℕ, i < k → ∫ y in (0:ℝ)..1, y ^ i * tm k y = 0
  | 0, i, h => absurd h (Nat.not_lt_zero i)
  | (k + 1), i, h => by
    have ih := tm_mom k
    have hA : ∫ x in (0:ℝ)..(1 / 2), x ^ i * tm (k + 1) x =
        (2:ℝ)⁻¹ • ∫ y in (0:ℝ)..1, (y / 2) ^ i * tm k y := by
      have h1 : ∫ x in (0:ℝ)..(1 / 2), x ^ i * tm (k + 1) x =
          ∫ x in (0:ℝ)..(1 / 2), (fun y => (y / 2) ^ i * tm k y) (2 * x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num)] at hx
        have hx2 : x ≤ 1 / 2 := hx.2
        simp only [tm, hx2, if_true]
        rw [mul_div_cancel_left₀ _ (two_ne_zero)]
      rw [h1]
      refine (intervalIntegral.integral_comp_mul_left (a := 0) (b := 1 / 2) (fun y => (y / 2) ^ i * tm k y) (c := 2) two_ne_zero).trans ?_
      norm_num
    have hB : ∫ x in (1 / 2 : ℝ)..1, x ^ i * tm (k + 1) x =
        (2:ℝ)⁻¹ • ∫ y in (0:ℝ)..1, -(((y + 1) / 2) ^ i * tm k y) := by
      have h1 : ∫ x in (1 / 2 : ℝ)..1, x ^ i * tm (k + 1) x =
          ∫ x in (1 / 2 : ℝ)..1, (fun y => -(((y + 1) / 2) ^ i * tm k y)) (2 * x - 1) := by
        apply intervalIntegral.integral_congr_ae
        refine Filter.Eventually.of_forall (fun x hx => ?_)
        rw [Set.uIoc_of_le (by norm_num)] at hx
        have hx2 : ¬ x ≤ 1 / 2 := not_le.mpr hx.1
        simp only [tm, hx2, if_false]
        rw [show (2 * x - 1 + 1) / 2 = x by ring]
        ring
      rw [h1]
      refine (intervalIntegral.integral_comp_mul_sub (a := 1 / 2) (b := 1) (fun y => -(((y + 1) / 2) ^ i * tm k y)) (c := 2) two_ne_zero 1).trans ?_
      norm_num
    have hpc : ∀ m : ℕ, Continuous (fun y : ℝ => y ^ m) := fun m => continuous_pow m
    rw [← intervalIntegral.integral_add_adjacent_intervals (tm_int (hpc i) (k + 1) 0 (1 / 2))
      (tm_int (hpc i) (k + 1) (1 / 2) 1), hA, hB, ← smul_add, intervalIntegral.integral_neg]
    have hc1 : Continuous (fun y : ℝ => (y / 2) ^ i) := by fun_prop
    have hc2 : Continuous (fun y : ℝ => ((y + 1) / 2) ^ i) := by fun_prop
    have hz : (∫ y in (0:ℝ)..1, ((y + 1) / 2) ^ i * tm k y) - ∫ y in (0:ℝ)..1, (y / 2) ^ i * tm k y = 0 := by
      rw [← intervalIntegral.integral_sub (tm_int hc2 k 0 1) (tm_int hc1 k 0 1)]
      simp_rw [binom]
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_eq_zero
        intro j hj
        rw [intervalIntegral.integral_const_mul, ih j (by have := Finset.mem_range.1 hj; omega), mul_zero]
      · intro j _
        exact (tm_int (hpc j) k 0 1).const_mul _
    rw [show (∫ y in (0:ℝ)..1, (y / 2) ^ i * tm k y) + -(∫ y in (0:ℝ)..1, ((y + 1) / 2) ^ i * tm k y) = 0 by linarith, smul_zero]

open OMA.S_mo_207449
open scoped ENNReal

lemma prof_bdd (f : Profile) (x : ℝ) : |f.val x| ≤ 1 :=
  abs_le.2 ⟨by linarith [(f.2.2 x).1], (f.2.2 x).2⟩

lemma norm_le_one (p : ℝ≥0∞) (f g : Profile) :
    eLpNorm (fun x => f.val x - g.val x) p (volume.restrict (Ioc (0:ℝ) 1)) ≤ 1 := by
  have := eLpNorm_le_of_ae_bound (μ := volume.restrict (Ioc (0:ℝ) 1)) (p := p)
    (f := fun x => f.val x - g.val x) (C := 1) (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_le]
      have h1 := f.2.2 x
      have h2 := g.2.2 x
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]))
  simpa using this

theorem main_aux : ∀ (n : ℕ) (p : ℝ≥0∞), (p = 1 ∨ p = 2 ∨ p = ⊤) →
    (⨆ f : Profile, diameter n p (fun i => moment f i)) = 1 ∧
    (⨅ f : Profile, diameter n p (fun i => moment f i)) = 0 := by
  intro n p hp
  have hp0 : p ≠ 0 := by rcases hp with h | h | h <;> rw [h] <;> simp
  have hmu : (volume.restrict (Ioc (0:ℝ) 1)) ≠ 0 := by
    intro h
    have := congrArg (fun m : Measure ℝ => m Set.univ) h
    simp at this
  constructor
  · apply le_antisymm
    · apply iSup_le; intro f
      unfold diameter
      apply iSup_le; intro f1; apply iSup_le; intro g1
      exact norm_le_one p f1.1 g1.1
    · let F : Profile := ⟨fun x => max (tm (n + 1) x) 0, (tm_meas _).max measurable_const, fun x => by
        show max (tm (n + 1) x) 0 ∈ Icc (0:ℝ) 1
        rcases tm_abs (n + 1) x with h | h <;> rw [h] <;> norm_num⟩
      let G : Profile := ⟨fun x => max (-tm (n + 1) x) 0, (tm_meas _).neg.max measurable_const, fun x => by
        show max (-tm (n + 1) x) 0 ∈ Icc (0:ℝ) 1
        rcases tm_abs (n + 1) x with h | h <;> rw [h] <;> norm_num⟩
      have hFG : ∀ i : Fin (n + 1), moment G i = moment F i := by
        intro i
        unfold moment
        symm
        rw [← sub_eq_zero, ← intervalIntegral.integral_sub
          (bdd_int (continuous_pow i) F.2.1 (prof_bdd F) 0 1)
          (bdd_int (continuous_pow i) G.2.1 (prof_bdd G) 0 1)]
        have e : (fun x : ℝ => x ^ (i : ℕ) * F.val x - x ^ (i : ℕ) * G.val x) =
            fun x => x ^ (i : ℕ) * tm (n + 1) x := by
          funext x
          show x ^ (i : ℕ) * max (tm (n + 1) x) 0 - x ^ (i : ℕ) * max (-tm (n + 1) x) 0 = _
          rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]
        rw [e]
        exact tm_mom (n + 1) i i.2
      refine le_trans ?_ (le_iSup _ F)
      unfold diameter
      refine le_trans ?_ (le_iSup _ ⟨F, fun i => rfl⟩)
      refine le_trans ?_ (le_iSup _ ⟨G, hFG⟩)
      have e : eLpNorm (fun x => F.val x - G.val x) p (volume.restrict (Ioc (0:ℝ) 1)) =
          eLpNorm (fun _ : ℝ => (1:ℝ)) p (volume.restrict (Ioc (0:ℝ) 1)) := by
        apply eLpNorm_congr_norm_ae
        refine Filter.Eventually.of_forall (fun x => ?_)
        show ‖max (tm (n + 1) x) 0 - max (-tm (n + 1) x) 0‖ = ‖(1:ℝ)‖
        rw [max_zero_sub_max_neg_zero_eq_self]
        rcases tm_abs (n + 1) x with h | h <;> rw [h] <;> norm_num
      show 1 ≤ eLpNorm (fun x => F.val x - G.val x) p (volume.restrict (Ioc (0:ℝ) 1))
      rw [e, eLpNorm_const _ hp0 hmu]
      simp
  · apply le_antisymm _ bot_le
    let Z : Profile := ⟨fun _ => 0, measurable_const, fun _ => by simp⟩
    refine le_trans (iInf_le _ Z) ?_
    unfold diameter
    apply iSup_le; intro f1; apply iSup_le; intro g1
    have hz : ∀ f : Profile, (∀ i : Fin (n + 1), moment f i = moment Z i) →
        f.val =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] 0 := by
      intro f hf
      have h0 := hf 0
      have hZ : moment Z ((0 : Fin (n + 1)) : ℕ) = 0 := by simp [moment, Z]
      rw [hZ] at h0
      unfold moment at h0
      simp only [Fin.val_zero, pow_zero, one_mul] at h0
      rw [intervalIntegral.integral_of_le zero_le_one] at h0
      refine (integral_eq_zero_iff_of_nonneg (fun x => (f.2.2 x).1) ?_).1 h0
      exact Integrable.of_bound f.2.1.aestronglyMeasurable 1
        (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact prof_bdd f x))
    have e : (fun x => f1.val.val x - g1.val.val x) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] 0 := by
      filter_upwards [hz f1.1 f1.2, hz g1.1 g1.2] with x h1 h2
      simp [h1, h2]
    rw [eLpNorm_congr_ae e, eLpNorm_zero]
    simp

end OMA.W232

theorem OMA.solution : type_of% @OMA.S_mo_207449.main := OMA.W232.main_aux
