import OMAStatements.S_arxiv_1903_08047
import Mathlib

namespace OMA.W267

noncomputable def g (v : ℝ) : ℝ := (3 * v + v ^ 3) / 4
noncomputable def wR (v : ℝ) : ℝ := 2 * (1 - v ^ 2) / (1 + v ^ 2) ^ 2
noncomputable def FWR (v : ℝ) : ℝ := (1 + v) ^ 2 / (1 + v ^ 2)
noncomputable def FMR (v : ℝ) : ℝ := -(1 - v ^ 2) ^ 2 / (4 * (1 + v ^ 2))
noncomputable def wZ (v : ℝ) : ℝ := √2 / ((1 + v ^ 2) * √(1 + v ^ 2))
noncomputable def FWZ (v : ℝ) : ℝ := 1 + √2 * v / √(1 + v ^ 2)
noncomputable def FMZ (v : ℝ) : ℝ := √2 * (v ^ 2 - 1) / (4 * √(1 + v ^ 2))

theorem dg (v : ℝ) : HasDerivAt g ((3 + 3 * v ^ 2) / 4) v := by
  have h := (((hasDerivAt_id' v).const_mul 3).add ((hasDerivAt_id' v).pow 3)).div_const 4
  have e : g = fun x => (3 * x + x ^ 3) / 4 := rfl
  rw [e]
  refine HasDerivAt.congr_deriv h ?_
  ring

theorem dFWR (v : ℝ) : HasDerivAt FWR (wR v) v := by
  have hN := ((hasDerivAt_id' v).const_add 1).pow 2
  have hD := ((hasDerivAt_id' v).pow 2).const_add 1
  have hne : (1 : ℝ) + v ^ 2 ≠ 0 := by positivity
  have h := hN.div hD hne
  have e : FWR = fun x => (1 + x) ^ 2 / (1 + x ^ 2) := rfl
  rw [e]
  refine HasDerivAt.congr_deriv h ?_
  symm
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  unfold wR
  field_simp
  ring

theorem dFMR (v : ℝ) : HasDerivAt FMR (g v * wR v) v := by
  have hN := (((hasDerivAt_id' v).pow 2).const_sub 1).pow 2
  have hD := (((hasDerivAt_id' v).pow 2).const_add 1).const_mul 4
  have hne : (4 : ℝ) * (1 + v ^ 2) ≠ 0 := by positivity
  have h := hN.neg.div hD hne
  have e : FMR = fun x => -(1 - x ^ 2) ^ 2 / (4 * (1 + x ^ 2)) := rfl
  rw [e]
  refine HasDerivAt.congr_deriv h ?_
  symm
  simp only [Pi.pow_apply, Pi.neg_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  unfold wR g
  field_simp
  ring

theorem dFWZ (v : ℝ) : HasDerivAt FWZ (wZ v) v := by
  have hpos : (0 : ℝ) < 1 + v ^ 2 := by positivity
  have hD := ((hasDerivAt_id' v).pow 2).const_add 1
  have hS := hD.sqrt hpos.ne'
  have hSne : √(1 + v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h := (((hasDerivAt_id' v).const_mul √2).div hS hSne).const_add 1
  have e : FWZ = fun x => 1 + √2 * x / √(1 + x ^ 2) := rfl
  rw [e]
  refine HasDerivAt.congr_deriv h ?_
  symm
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  unfold wZ
  have hS2 : √(1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt hpos.le
  generalize √(1 + v ^ 2) = S at *
  have hv : 1 + v ^ 2 = S ^ 2 := hS2.symm
  rw [hv]
  have hv2 : v ^ 2 = S ^ 2 - 1 := by linarith
  have e2 : √2 * v * (2 * v / (2 * S)) = √2 * (S ^ 2 - 1) / S := by
    rw [← hv2]
    field_simp
  rw [e2]
  field_simp
  ring

theorem dFMZ (v : ℝ) : HasDerivAt FMZ (g v * wZ v) v := by
  have hpos : (0 : ℝ) < 1 + v ^ 2 := by positivity
  have hD := ((hasDerivAt_id' v).pow 2).const_add 1
  have hS := (hD.sqrt hpos.ne').const_mul 4
  have hSne : 4 * √(1 + v ^ 2) ≠ 0 := by
    have := Real.sqrt_pos.mpr hpos
    positivity
  have h := ((((hasDerivAt_id' v).pow 2).sub_const 1).const_mul √2).div hS hSne
  have e : FMZ = fun x => √2 * (x ^ 2 - 1) / (4 * √(1 + x ^ 2)) := rfl
  rw [e]
  refine HasDerivAt.congr_deriv h ?_
  symm
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  unfold wZ g
  have hS2 : √(1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt hpos.le
  have hSp : 0 < √(1 + v ^ 2) := Real.sqrt_pos.mpr hpos
  generalize √(1 + v ^ 2) = S at *
  have hv : 1 + v ^ 2 = S ^ 2 := hS2.symm
  have hv2 : v ^ 2 = S ^ 2 - 1 := by linarith
  have hv3 : v ^ 3 = v * (S ^ 2 - 1) := by rw [← hv2]; ring
  rw [hv, hv3, hv2]
  field_simp
  ring

theorem cg : Continuous g := by unfold g; fun_prop

theorem cwR : Continuous wR := by
  unfold wR
  exact Continuous.div (by fun_prop) (by fun_prop) (fun v => by positivity)

theorem cwZ : Continuous wZ := by
  unfold wZ
  refine Continuous.div (by fun_prop) (by fun_prop) (fun v => ?_)
  have : 0 < √(1 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

theorem intWR (a b : ℝ) : (∫ v in a..b, wR v) = FWR b - FWR a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dFWR x) (cwR.intervalIntegrable _ _)

theorem intMR (a b : ℝ) : (∫ v in a..b, g v * wR v) = FMR b - FMR a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dFMR x)
    ((cg.mul cwR).intervalIntegrable _ _)

theorem intWZ (a b : ℝ) : (∫ v in a..b, wZ v) = FWZ b - FWZ a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dFWZ x) (cwZ.intervalIntegrable _ _)

theorem intMZ (a b : ℝ) : (∫ v in a..b, g v * wZ v) = FMZ b - FMZ a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dFMZ x)
    ((cg.mul cwZ).intervalIntegrable _ _)

theorem r2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem r2ne : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'

theorem FWRm : FWR (-1) = 0 := by norm_num [FWR]
theorem FWRp : FWR 1 = 2 := by norm_num [FWR]
theorem FMRm : FMR (-1) = 0 := by norm_num [FMR]
theorem FMRp : FMR 1 = 0 := by norm_num [FMR]
theorem FMZm : FMZ (-1) = 0 := by norm_num [FMZ]
theorem FMZp : FMZ 1 = 0 := by norm_num [FMZ]
theorem FWZm : FWZ (-1) = 0 := by
  unfold FWZ
  have e : (1 : ℝ) + (-1) ^ 2 = 2 := by norm_num
  rw [e]
  have := r2ne
  field_simp
  ring
theorem FWZp : FWZ 1 = 2 := by
  unfold FWZ
  have e : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
  rw [e]
  have := r2ne
  field_simp
  ring

theorem sumR (u : ℝ) (h1 : -1 < u) (h2 : u < 1) :
    (FMR u - FMR (-1)) / (FWR u - FWR (-1)) + (FMR 1 - FMR u) / (FWR 1 - FWR u) = u := by
  rw [FMRm, FWRm, FMRp, FWRp, sub_zero, sub_zero, zero_sub]
  have a1 : (1 : ℝ) + u ≠ 0 := by linarith
  have a2 : (1 : ℝ) - u ≠ 0 := by linarith
  have a3 : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
  have hden : 2 - FWR u = (1 - u) ^ 2 / (1 + u ^ 2) := by
    unfold FWR
    field_simp
    ring
  rw [hden]
  unfold FMR FWR
  field_simp
  ring

theorem sumZ (u : ℝ) (h1 : -1 < u) (h2 : u < 1) :
    (FMZ u - FMZ (-1)) / (FWZ u - FWZ (-1)) + (FMZ 1 - FMZ u) / (FWZ 1 - FWZ u) = u := by
  rw [FMZm, FWZm, FMZp, FWZp, sub_zero, sub_zero, zero_sub]
  have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
  have hS2 : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hpos.le
  have hSp : 0 < √(1 + u ^ 2) := Real.sqrt_pos.mpr hpos
  have hr := r2
  unfold FMZ FWZ
  generalize √(1 + u ^ 2) = S at *
  generalize √(2 : ℝ) = r at *
  have hSne : S ≠ 0 := hSp.ne'
  have hprod : (1 + r * u / S) * (2 - (1 + r * u / S)) = (1 - u ^ 2) / (1 + u ^ 2) := by
    have : (1 + r * u / S) * (2 - (1 + r * u / S)) = 1 - r ^ 2 * u ^ 2 / S ^ 2 := by
      field_simp
      ring
    rw [this, hr, hS2]
    field_simp
    ring
  have hu : (0 : ℝ) < 1 - u ^ 2 := by nlinarith
  have hne : (1 + r * u / S) * (2 - (1 + r * u / S)) ≠ 0 := by
    rw [hprod]
    positivity
  have hW := left_ne_zero_of_mul hne
  have hW2 := right_ne_zero_of_mul hne
  have hnum : r * (u ^ 2 - 1) / (4 * S) * (2 - (1 + r * u / S)) +
      (1 + r * u / S) * (-(r * (u ^ 2 - 1) / (4 * S))) = u * ((1 - u ^ 2) / (1 + u ^ 2)) := by
    have : r * (u ^ 2 - 1) / (4 * S) * (2 - (1 + r * u / S)) +
        (1 + r * u / S) * (-(r * (u ^ 2 - 1) / (4 * S))) = -(r ^ 2 * u * (u ^ 2 - 1)) / (2 * S ^ 2) := by
      field_simp
      ring
    rw [this, hr, hS2]
    field_simp
    ring
  rw [div_add_div _ _ hW hW2, div_eq_iff hne, hnum, hprod]

theorem neq : (FWR (1 / 2) - FWR (-1)) / 2 ≠ (FWZ (1 / 2) - FWZ (-1)) / 2 := by
  intro heq
  rw [FWRm, FWZm] at heq
  have a1 : FWR (1 / 2) = 9 / 5 := by norm_num [FWR]
  rw [a1] at heq
  unfold FWZ at heq
  have ht : √2 * (1 / 2) / √(1 + (1 / 2 : ℝ) ^ 2) = 4 / 5 := by linarith
  have hsq : (√2 * (1 / 2) / √(1 + (1 / 2 : ℝ) ^ 2)) ^ 2 = 2 / 5 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  rw [ht] at hsq
  norm_num at hsq

open OMA.S_arxiv_1903_08047 in
noncomputable def C0 : Coordinate where
  value := g
  continuous := cg.continuousOn
  monotone := by
    intro a _ b _ hab
    have h3 : 0 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
    have := mul_nonneg (sub_pos.mpr hab).le h3
    show (3 * a + a ^ 3) / 4 < (3 * b + b ^ 3) / 4
    nlinarith
  left := by norm_num [g]
  right := by norm_num [g]
  derivative_pos := by
    intro u _
    rw [(dg u).deriv]
    positivity

open OMA.S_arxiv_1903_08047 in
noncomputable def PR : ParentDensity where
  weight := wR
  continuous := cwR.continuousOn
  positive := by
    intro u hu
    have h1 : -1 < u := hu.1
    have h2 : u < 1 := hu.2
    have : (0 : ℝ) < 1 - u ^ 2 := by nlinarith
    unfold wR
    positivity
  mass := by rw [intWR, FWRm, FWRp]; norm_num

open OMA.S_arxiv_1903_08047 in
noncomputable def PZ : ParentDensity where
  weight := wZ
  continuous := cwZ.continuousOn
  positive := by
    intro u _
    have : 0 < √(1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
    unfold wZ
    positivity
  mass := by rw [intWZ, FWZm, FWZp]; norm_num

open OMA.S_arxiv_1903_08047 in
theorem medEq (u : ℝ) (h1 : -1 < u) (h2 : u < 1) :
    medianRegression C0 PR u = medianRegression C0 PZ u := by
  show (g u + (∫ v in (-1 : ℝ)..u, g v * wR v) / (∫ v in (-1 : ℝ)..u, wR v) +
      (∫ v in u..(1 : ℝ), g v * wR v) / (∫ v in u..(1 : ℝ), wR v)) / 3 =
    (g u + (∫ v in (-1 : ℝ)..u, g v * wZ v) / (∫ v in (-1 : ℝ)..u, wZ v) +
      (∫ v in u..(1 : ℝ), g v * wZ v) / (∫ v in u..(1 : ℝ), wZ v)) / 3
  simp only [intWR, intMR, intWZ, intMZ]
  have e1 := sumR u h1 h2
  have e2 := sumZ u h1 h2
  linear_combination (e1 - e2) / 3

end OMA.W267

open OMA.S_arxiv_1903_08047 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1903_08047.main) := by
  intro h
  have key := h OMA.W267.C0 OMA.W267.PR OMA.W267.PZ
    (fun u hu => OMA.W267.medEq u hu.1 hu.2) (1 / 2) ⟨by norm_num, by norm_num⟩
  have k2 : (∫ v in (-1 : ℝ)..(1 / 2), OMA.W267.wR v) / 2 =
      (∫ v in (-1 : ℝ)..(1 / 2), OMA.W267.wZ v) / 2 := key
  rw [OMA.W267.intWR, OMA.W267.intWZ] at k2
  exact OMA.W267.neq k2
