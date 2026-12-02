import OMAStatements.S_mo_302846
import Mathlib

namespace OMA.W233

open MeasureTheory Function Filter Topology

lemma pt_split (f : ℝ × ℝ → ENNReal) (hf0 : f (0, 0) = 0) (u v : ℝ → ℝ)
    (hd : Disjoint (tsupport u) (tsupport v)) (x : ℝ) :
    f ((fun y => u y + v y) x, deriv (fun y => u y + v y) x)
      = f (u x, deriv u x) + f (v x, deriv v x) := by
  by_cases hx : x ∈ tsupport v
  · have hu : x ∉ tsupport u := fun h => hd.ne_of_mem h hx rfl
    have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport hu
    have hdu : deriv u x = 0 := deriv_of_notMem_tsupport hu
    have hev : (fun y => u y + v y) =ᶠ[𝓝 x] v := by
      rw [notMem_tsupport_iff_eventuallyEq] at hu
      filter_upwards [hu] with y hy
      simp [hy]
    rw [hev.deriv_eq, hdu]
    simp [hu0, hf0]
  · have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hdv : deriv v x = 0 := deriv_of_notMem_tsupport hx
    have hev : (fun y => u y + v y) =ᶠ[𝓝 x] u := by
      rw [notMem_tsupport_iff_eventuallyEq] at hx
      filter_upwards [hx] with y hy
      simp [hy]
    rw [hev.deriv_eq, hdv]
    simp [hv0, hf0]

lemma abs_split (u v : ℝ → ℝ) (hd : Disjoint (tsupport u) (tsupport v)) (x : ℝ) :
    |u x + v x| = |u x| + |v x| := by
  by_cases hx : x ∈ tsupport v
  · have hu : x ∉ tsupport u := fun h => hd.ne_of_mem h hx rfl
    simp [image_eq_zero_of_notMem_tsupport hu]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end OMA.W233

open MeasureTheory Function in
theorem OMA.solution : type_of% @OMA.S_mo_302846.main := by
  have P1 : ∀ (u v : ℝ → ℝ), u =ᵐ[volume] v →
      OMA.S_mo_302846.functional u = OMA.S_mo_302846.functional v := by
    intro u v h
    unfold OMA.S_mo_302846.functional
    congr 2
    apply integral_congr_ae
    filter_upwards [h] with x hx
    simp [hx]
  have P2 : ∀ (u : ℝ → ℝ) (z : ℝ), OMA.S_mo_302846.functional (fun x => u (x - z))
      = OMA.S_mo_302846.functional u := by
    intro u z
    unfold OMA.S_mo_302846.functional
    congr 2
    exact integral_sub_right_eq_self (fun x => |u x|) z
  refine ⟨P1, P2, ?_⟩
  rintro ⟨f, hf, h⟩
  have h0 : f (0, 0) = 0 := by
    have := h (fun _ => 0) contDiff_const HasCompactSupport.zero
    simp only [OMA.S_mo_302846.functional, deriv_const', lintegral_const,
      Real.volume_univ] at this
    simp only [abs_zero, integral_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, ENNReal.ofReal_zero] at this
    by_contra hne
    rw [ENNReal.mul_top hne] at this
    exact ENNReal.zero_ne_top this
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let u : ℝ → ℝ := fun x => φ x
  let v : ℝ → ℝ := fun x => u (x - 5)
  let w : ℝ → ℝ := fun x => u x + v x
  have hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u := φ.contDiff
  have huc : HasCompactSupport u := φ.hasCompactSupport
  have hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v := hu.comp (contDiff_id.sub contDiff_const)
  have hvc : HasCompactSupport v := huc.comp_homeomorph (Homeomorph.subRight (5 : ℝ))
  have hw : ContDiff ℝ (↑(⊤ : ℕ∞)) w := hu.add hv
  have hwc : HasCompactSupport w := huc.add hvc
  have htu : tsupport u ⊆ Metric.closedBall 0 2 := by
    simp only [u, φ]
    rw [φ.tsupport_eq]
  have htv : tsupport v ⊆ Metric.closedBall 5 2 := by
    intro x hx
    have : x - 5 ∈ tsupport u := by
      have h1 : tsupport v = (Homeomorph.subRight (5 : ℝ)) ⁻¹' tsupport u :=
        tsupport_comp_eq_preimage u (Homeomorph.subRight (5 : ℝ))
      rw [h1] at hx
      exact hx
    have h2 := htu this
    simp only [Metric.mem_closedBall, Real.dist_eq] at h2 ⊢
    simpa using h2
  have hd : Disjoint (tsupport u) (tsupport v) := by
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have a := htu hx
    have b := htv hx'
    simp only [Metric.mem_closedBall, Real.dist_eq] at a b
    rw [abs_le] at a b
    linarith [a.1, a.2, b.1, b.2]
  have hmu : Measurable (fun x => f (u x, deriv u x)) :=
    hf.comp (hu.continuous.measurable.prodMk (measurable_deriv u))
  have hlin : OMA.S_mo_302846.functional w
      = OMA.S_mo_302846.functional u + OMA.S_mo_302846.functional u := by
    have hfv : OMA.S_mo_302846.functional v = OMA.S_mo_302846.functional u := P2 u 5
    rw [h w hw hwc]
    nth_rewrite 2 [← hfv]
    rw [h u hu huc, h v hv hvc]
    rw [← lintegral_add_left hmu]
    congr 1
    funext x
    exact OMA.W233.pt_split f h0 u v hd x
  set a := ∫ x, |u x| with ha
  have hapos : 0 < a := by
    have : ∫ x, |u x| = ∫ x, φ x := by
      congr 1
      funext x
      exact abs_of_nonneg (φ.nonneg)
    rw [ha, this]
    exact φ.integral_pos
  have hiu : Integrable (fun x => |u x|) :=
    (continuous_abs.comp hu.continuous).integrable_of_hasCompactSupport
      (huc.comp_left abs_zero)
  have hiv : Integrable (fun x => |v x|) :=
    (continuous_abs.comp hv.continuous).integrable_of_hasCompactSupport
      (hvc.comp_left abs_zero)
  have hwint : ∫ x, |w x| = 2 * a := by
    have e1 : (fun x => |w x|) = fun x => |u x| + |v x| := by
      funext x
      exact OMA.W233.abs_split u v hd x
    rw [e1, integral_add hiu hiv]
    have : ∫ x, |v x| = a := integral_sub_right_eq_self (fun x => |u x|) 5
    rw [this]
    ring
  unfold OMA.S_mo_302846.functional at hlin
  rw [hwint, ← ha, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at hlin
  rw [ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by positivity)] at hlin
  nlinarith
