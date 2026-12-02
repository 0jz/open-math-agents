import OMAStatements.S_mo_464197
import Mathlib

open OMA.S_mo_464197

private noncomputable def mLaw (x : ℤ) : ℝ :=
  if x = 0 then (3 : ℝ) / 4 else (1 : ℝ) / 8 * (1 / 2 : ℝ) ^ x.natAbs

private lemma mLaw_nonneg (x : ℤ) : 0 ≤ mLaw x := by
  unfold mLaw
  split_ifs <;> positivity

private lemma mLaw_neg (x : ℤ) : mLaw (-x) = mLaw x := by
  unfold mLaw
  simp

private lemma hasSum_half_succ : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
  rw [hval] at h
  have hfun : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) = fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n; ring
  rw [hfun]
  exact h

private lemma hasSum_mLaw : HasSum mLaw 1 := by
  let f0 : ℤ → ℝ := fun x => if x = 0 then (3 : ℝ) / 4 else 0
  let fpos : ℤ → ℝ := fun x => if 0 < x then (1 : ℝ) / 8 * (1 / 2 : ℝ) ^ x.natAbs else 0
  let fneg : ℤ → ℝ := fun x => if x < 0 then (1 : ℝ) / 8 * (1 / 2 : ℝ) ^ x.natAbs else 0
  have h0 : HasSum f0 (3 / 4) := hasSum_ite_eq (0 : ℤ) ((3 : ℝ) / 4)
  have hpos : HasSum fpos (1 / 8) := by
    have hinj : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) := by
      intro a b h; dsimp only at h; omega
    have hcomp : fpos ∘ (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) =
        fun n : ℕ => (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
      ext n
      have hposn : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
      have habs : (((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := Int.natAbs_natCast (n + 1)
      simp only [Function.comp_apply, fpos, hposn, ↓reduceIte, habs]
    have hsupp : ∀ x : ℤ, x ∉ Set.range (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) → fpos x = 0 := by
      intro x hx
      have hle : ¬ (0 < x) := by
        intro hgt
        apply hx
        refine ⟨(x - 1).toNat, ?_⟩
        dsimp only
        omega
      simp [fpos, hle]
    rw [← Function.Injective.hasSum_iff hinj hsupp, hcomp]
    simpa using hasSum_half_succ.mul_left (1 / 8 : ℝ)
  have hneg : HasSum fneg (1 / 8) := by
    have hinj : Function.Injective (fun n : ℕ => -((n + 1 : ℕ) : ℤ)) := by
      intro a b h; dsimp only at h; omega
    have hcomp : fneg ∘ (fun n : ℕ => -((n + 1 : ℕ) : ℤ)) =
        fun n : ℕ => (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
      ext n
      have hnegn : -((n + 1 : ℕ) : ℤ) < 0 := by omega
      have habs : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by
        rw [Int.natAbs_neg, Int.natAbs_natCast]
      simp only [Function.comp_apply, fneg, hnegn, ↓reduceIte, habs]
    have hsupp : ∀ x : ℤ, x ∉ Set.range (fun n : ℕ => -((n + 1 : ℕ) : ℤ)) → fneg x = 0 := by
      intro x hx
      have hge : ¬ (x < 0) := by
        intro hlt
        apply hx
        refine ⟨(-x - 1).toNat, ?_⟩
        dsimp only
        omega
      simp [fneg, hge]
    rw [← Function.Injective.hasSum_iff hinj hsupp, hcomp]
    simpa using hasSum_half_succ.mul_left (1 / 8 : ℝ)
  have heq : mLaw = fun x => f0 x + fpos x + fneg x := by
    ext x
    unfold mLaw f0 fpos fneg
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have hne : x ≠ 0 := hlt.ne
      have hnotgt : ¬ (0 < x) := by omega
      simp [hlt, hne, hnotgt]
    · simp
    · have hne : x ≠ 0 := hgt.ne'
      have hnotlt : ¬ (x < 0) := by omega
      simp [hgt, hne, hnotlt]
  rw [heq]
  have hsum := (h0.add hpos).add hneg
  have h1 : (3 : ℝ) / 4 + 1 / 8 + 1 / 8 = 1 := by norm_num
  rwa [h1] at hsum

private lemma wave_add_wave_neg (t : ℝ) (n : ℤ) :
    wave t n + wave t (-n) = ((2 * Real.cos ((n : ℝ) * t) : ℝ) : ℂ) := by
  unfold wave
  have h1 : (↑(((-n : ℤ) : ℝ) * t) * Complex.I) = -(↑((n : ℝ) * t) * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.ofReal_mul (2 : ℝ) (Real.cos ((n : ℝ) * t)), Complex.ofReal_cos, Complex.cos]
  have h3 : -(↑((n : ℝ) * t) : ℂ) * Complex.I = -(↑((n : ℝ) * t) * Complex.I) := by ring
  rw [h3]
  push_cast
  ring

private noncomputable def char1Real (t : ℝ) : ℝ :=
  (3 : ℝ) / 4 + ∑' n : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * t)

private lemma char1_mLaw_eq_real (t : ℝ) : char1 mLaw t = (char1Real t : ℂ) := by
  let g0 : ℤ → ℂ := fun x => if x = 0 then ((3 / 4 : ℝ) : ℂ) else 0
  let gpos : ℤ → ℂ := fun x =>
    if 0 < x then (((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ x.natAbs : ℝ) : ℂ) * wave t x else 0
  let gneg : ℤ → ℂ := fun x =>
    if x < 0 then (((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ x.natAbs : ℝ) : ℂ) * wave t x else 0
  have hsum_pos : Summable (fun n : ℕ =>
      (((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) * wave t ((n + 1 : ℕ) : ℤ)) := by
    apply Summable.of_norm_bounded (g := fun n : ℕ => (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (n + 1))
      (hasSum_half_succ.mul_left (1 / 8 : ℝ)).summable
    intro n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hw : ‖wave t ((n + 1 : ℕ) : ℤ)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [hw, mul_one]
  have hsum_neg : Summable (fun n : ℕ =>
      (((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) * wave t (-((n + 1 : ℕ) : ℤ))) := by
    apply Summable.of_norm_bounded (g := fun n : ℕ => (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (n + 1))
      (hasSum_half_succ.mul_left (1 / 8 : ℝ)).summable
    intro n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hw : ‖wave t (-((n + 1 : ℕ) : ℤ))‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [hw, mul_one]
  have hg0 : HasSum g0 ((3 / 4 : ℝ) : ℂ) := hasSum_ite_eq (0 : ℤ) ((3 / 4 : ℝ) : ℂ)
  have hgpos : HasSum gpos (∑' n : ℕ,
      (((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) * wave t ((n + 1 : ℕ) : ℤ)) := by
    have hinj : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) := by
      intro a b h; dsimp only at h; omega
    have hcomp : gpos ∘ (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) =
        fun n : ℕ => (((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) * wave t ((n + 1 : ℕ) : ℤ) := by
      ext n
      have hposn : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
      have habs : (((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := Int.natAbs_natCast (n + 1)
      simp only [Function.comp_apply, gpos, hposn, ↓reduceIte, habs]
    have hsupp : ∀ x : ℤ, x ∉ Set.range (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) → gpos x = 0 := by
      intro x hx
      have hle : ¬ (0 < x) := fun hgt => hx ⟨(x - 1).toNat, by dsimp only; omega⟩
      simp [gpos, hle]
    rw [← Function.Injective.hasSum_iff hinj hsupp, hcomp]
    exact hsum_pos.hasSum
  have hgneg : HasSum gneg (∑' n : ℕ,
      (((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) * wave t (-((n + 1 : ℕ) : ℤ))) := by
    have hinj : Function.Injective (fun n : ℕ => -((n + 1 : ℕ) : ℤ)) := by
      intro a b h; dsimp only at h; omega
    have hcomp : gneg ∘ (fun n : ℕ => -((n + 1 : ℕ) : ℤ)) =
        fun n : ℕ => (((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) * wave t (-((n + 1 : ℕ) : ℤ)) := by
      ext n
      have hnegn : -((n + 1 : ℕ) : ℤ) < 0 := by omega
      have habs : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by
        rw [Int.natAbs_neg, Int.natAbs_natCast]
      simp only [Function.comp_apply, gneg, hnegn, ↓reduceIte, habs]
    have hsupp : ∀ x : ℤ, x ∉ Set.range (fun n : ℕ => -((n + 1 : ℕ) : ℤ)) → gneg x = 0 := by
      intro x hx
      have hge : ¬ (x < 0) := fun hlt => hx ⟨(-x - 1).toNat, by dsimp only; omega⟩
      simp [gneg, hge]
    rw [← Function.Injective.hasSum_iff hinj hsupp, hcomp]
    exact hsum_neg.hasSum
  have heq : (fun x : ℤ => (mLaw x : ℂ) * wave t x) = fun x => g0 x + gpos x + gneg x := by
    ext x
    unfold mLaw g0 gpos gneg
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have hne : x ≠ 0 := hlt.ne
      have hnotgt : ¬ (0 < x) := by omega
      simp [hlt, hne, hnotgt]
    · simp [wave]
    · have hne : x ≠ 0 := hgt.ne'
      have hnotlt : ¬ (x < 0) := by omega
      simp [hgt, hne, hnotlt]
  have hchar : HasSum (fun x : ℤ => (mLaw x : ℂ) * wave t x)
      (((3 / 4 : ℝ) : ℂ) +
        (∑' n : ℕ, (((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) * wave t ((n + 1 : ℕ) : ℤ)) +
        (∑' n : ℕ, (((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) * wave t (-((n + 1 : ℕ) : ℤ)))) := by
    rw [heq]
    exact (hg0.add hgpos).add hgneg
  unfold char1 char1Real
  rw [hchar.tsum_eq, add_assoc, ← hsum_pos.tsum_add hsum_neg]
  rw [Complex.ofReal_add, Complex.ofReal_tsum]
  congr 1
  congr 1
  ext n
  rw [← mul_add, wave_add_wave_neg t ((n + 1 : ℕ) : ℤ)]
  push_cast
  ring

private lemma char1Real_ge_half (t : ℝ) : (1 : ℝ) / 2 ≤ char1Real t := by
  unfold char1Real
  have hsumm_abs : Summable (fun n : ℕ => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) :=
    (hasSum_half_succ.mul_left (1 / 4 : ℝ)).summable
  have hsumm : Summable (fun n : ℕ =>
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * t)) := by
    apply Summable.of_norm_bounded hsumm_abs
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hcos : |Real.cos (((n + 1 : ℕ) : ℝ) * t)| ≤ 1 := Real.abs_cos_le_one _
    nlinarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) by positivity]
  have hle : ∑' n : ℕ, -((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) ≤
      ∑' n : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * t) := by
    apply hsumm_abs.neg.tsum_le_tsum _ hsumm
    intro n
    have hcos : -1 ≤ Real.cos (((n + 1 : ℕ) : ℝ) * t) := Real.neg_one_le_cos _
    nlinarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) by positivity]
  have hval : ∑' n : ℕ, -((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) = -(1 / 4 : ℝ) := by
    rw [tsum_neg, (hasSum_half_succ.mul_left (1 / 4 : ℝ)).tsum_eq]
    ring
  linarith

private lemma hasSum_mLaw_wave (t : ℝ) :
    HasSum (fun x : ℤ => (mLaw x : ℂ) * wave t x) (char1 mLaw t) := by
  have hsumm : Summable (fun x : ℤ => (mLaw x : ℂ) * wave t x) := by
    apply Summable.of_norm_bounded hasSum_mLaw.summable
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mLaw_nonneg x)]
    have hw : ‖wave t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [hw, mul_one]
  exact hsumm.hasSum

private def uVec (s : ℕ) (x : ℤ) : ℝ :=
  if x = (s : ℤ) then 1 else if x = -(s : ℤ) then 1 else if x = 0 then -2 else 0

private lemma hasSum_uVec_zero (s : ℕ) (hs : 1 ≤ s) : HasSum (uVec s) 0 := by
  have hsupp : ∀ x : ℤ, x ∉ ({(s : ℤ), -(s : ℤ), 0} : Finset ℤ) → uVec s x = 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [uVec, hx.1, hx.2.1, hx.2.2]
  have hsum : HasSum (uVec s) (∑ x ∈ ({(s : ℤ), -(s : ℤ), 0} : Finset ℤ), uVec s x) :=
    hasSum_sum_of_ne_finset_zero hsupp
  have hne1 : (s : ℤ) ≠ -(s : ℤ) := by omega
  have hne2 : (s : ℤ) ≠ 0 := by omega
  have hne3 : -(s : ℤ) ≠ 0 := by omega
  have hval : ∑ x ∈ ({(s : ℤ), -(s : ℤ), 0} : Finset ℤ), uVec s x = 0 := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp [uVec, hne1.symm, hne2.symm, hne3.symm]
      ring
    · simp [hne3]
    · simp [hne1]; omega
  rwa [hval] at hsum

private lemma hasSum_uVec_wave (s : ℕ) (hs : 1 ≤ s) (t : ℝ) :
    HasSum (fun x : ℤ => (uVec s x : ℂ) * wave t x)
      (((2 * Real.cos ((s : ℝ) * t) - 2 : ℝ) : ℂ)) := by
  have hsupp : ∀ x : ℤ, x ∉ ({(s : ℤ), -(s : ℤ), 0} : Finset ℤ) →
      (uVec s x : ℂ) * wave t x = 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [uVec, hx.1, hx.2.1, hx.2.2]
  have hsum : HasSum (fun x : ℤ => (uVec s x : ℂ) * wave t x)
      (∑ x ∈ ({(s : ℤ), -(s : ℤ), 0} : Finset ℤ), (uVec s x : ℂ) * wave t x) :=
    hasSum_sum_of_ne_finset_zero hsupp
  have hne1 : (s : ℤ) ≠ -(s : ℤ) := by omega
  have hne2 : (s : ℤ) ≠ 0 := by omega
  have hne3 : -(s : ℤ) ≠ 0 := by omega
  have hval : ∑ x ∈ ({(s : ℤ), -(s : ℤ), 0} : Finset ℤ), (uVec s x : ℂ) * wave t x =
      (((2 * Real.cos ((s : ℝ) * t) - 2 : ℝ) : ℂ)) := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [uVec, ↓reduceIte, hne1.symm, hne2.symm, hne3.symm, Complex.ofReal_one,
        Complex.ofReal_neg, Complex.ofReal_ofNat, one_mul]
      have hw0 : wave t 0 = 1 := by simp [wave]
      rw [hw0, mul_one, ← add_assoc, wave_add_wave_neg t (s : ℤ)]
      push_cast
      ring
    · simp [hne3]
    · simp [hne1]; omega
  rwa [hval] at hsum

theorem OMA.solution : type_of% @OMA.S_mo_464197.main := by
  refine ⟨mLaw, mLaw_nonneg, hasSum_mLaw, fun err amp herr hamp => ?_⟩
  have hchoose : ∀ n : ℕ, ∃ s : ℕ,
      1 ≤ s ∧ 3 / err n < (2 : ℝ) ^ s ∧ amp n / 3 < (2 : ℝ) ^ s := by
    intro n
    obtain ⟨k, hk⟩ := exists_nat_gt (max (3 / err n) (amp n / 3))
    refine ⟨max k 1, le_max_right k 1, ?_, ?_⟩
    · have hlt1 : 3 / err n < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
      have hlt2 : (k : ℝ) < (2 : ℝ) ^ (max k 1) := by
        exact_mod_cast lt_of_le_of_lt (le_max_left k 1) Nat.lt_two_pow_self
      linarith
    · have hlt1 : amp n / 3 < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
      have hlt2 : (k : ℝ) < (2 : ℝ) ^ (max k 1) := by
        exact_mod_cast lt_of_le_of_lt (le_max_left k 1) Nat.lt_two_pow_self
      linarith
  choose sNat hs1 hs_err hs_amp using hchoose
  let δ : ℕ → ℝ := fun n => (3 : ℝ) / 8 * mLaw (sNat n : ℤ)
  let J : ℕ → ℤ → ℤ → ℝ := fun n x y => mLaw x * mLaw y + δ n * uVec (sNat n) x * uVec (sNat n) y
  refine ⟨J, fun n => (sNat n : ℤ), fun n => ?_⟩
  have hs_pos : 1 ≤ sNat n := hs1 n
  have hs0 : sNat n ≠ 0 := by omega
  have hs_ne : (sNat n : ℤ) ≠ 0 := by omega
  have hm_s : mLaw (sNat n : ℤ) = (1 : ℝ) / 8 * (1 / 2 : ℝ) ^ (sNat n) := by
    simp [mLaw, hs0]
  have hm_s_pos : 0 < mLaw (sNat n : ℤ) := by rw [hm_s]; positivity
  have hδ_pos : 0 < δ n := by dsimp only [δ]; positivity
  have hm0 : mLaw 0 = 3 / 4 := by simp [mLaw]
  have h2δ : 2 * δ n = mLaw 0 * mLaw (sNat n : ℤ) := by
    dsimp only [δ]; rw [hm0]; ring
  refine ⟨?_, ?_, ?_, ?_, hm_s_pos, ?_⟩
  · intro x y
    dsimp only [J]
    by_cases hx0 : x = 0
    · subst hx0
      have hux : uVec (sNat n) 0 = -2 := by simp [uVec, hs_ne.symm, (neg_ne_zero.mpr hs_ne).symm]
      rw [hux]
      by_cases hy1 : y = (sNat n : ℤ)
      · subst hy1
        have huy : uVec (sNat n) (sNat n : ℤ) = 1 := by simp [uVec]
        rw [huy]; linarith
      · by_cases hy2 : y = -(sNat n : ℤ)
        · subst hy2
          have huy : uVec (sNat n) (-(sNat n : ℤ)) = 1 := by
            simp [uVec, show -(sNat n : ℤ) ≠ (sNat n : ℤ) by omega]
          rw [huy, mLaw_neg]; linarith
        · by_cases hy0 : y = 0
          · subst hy0
            rw [hux]; nlinarith [mLaw_nonneg 0]
          · have huy : uVec (sNat n) y = 0 := by simp [uVec, hy1, hy2, hy0]
            rw [huy]; nlinarith [mLaw_nonneg 0, mLaw_nonneg y]
    · by_cases hy0 : y = 0
      · subst hy0
        have huy : uVec (sNat n) 0 = -2 := by simp [uVec, hs_ne.symm, (neg_ne_zero.mpr hs_ne).symm]
        rw [huy]
        by_cases hx1 : x = (sNat n : ℤ)
        · subst hx1
          have hux : uVec (sNat n) (sNat n : ℤ) = 1 := by simp [uVec]
          rw [hux]; linarith
        · by_cases hx2 : x = -(sNat n : ℤ)
          · subst hx2
            have hux : uVec (sNat n) (-(sNat n : ℤ)) = 1 := by
              simp [uVec, show -(sNat n : ℤ) ≠ (sNat n : ℤ) by omega]
            rw [hux, mLaw_neg]; linarith
          · have hux : uVec (sNat n) x = 0 := by simp [uVec, hx1, hx2, hx0]
            rw [hux]; nlinarith [mLaw_nonneg x, mLaw_nonneg 0]
      · have hux : 0 ≤ uVec (sNat n) x := by unfold uVec; split_ifs <;> norm_num
        have huy : 0 ≤ uVec (sNat n) y := by unfold uVec; split_ifs <;> norm_num
        have hmxy : 0 ≤ mLaw x * mLaw y := mul_nonneg (mLaw_nonneg x) (mLaw_nonneg y)
        nlinarith [mul_nonneg hux huy]
  · intro x
    have h1 := hasSum_mLaw.mul_left (mLaw x)
    have h2 := (hasSum_uVec_zero (sNat n) hs_pos).mul_left (δ n * uVec (sNat n) x)
    simpa [J] using h1.add h2
  · intro y
    have h1 := hasSum_mLaw.mul_right (mLaw y)
    have h2 : HasSum (fun x => δ n * uVec (sNat n) x * uVec (sNat n) y) 0 := by
      have h := ((hasSum_uVec_zero (sNat n) hs_pos).mul_left (δ n)).mul_right (uVec (sNat n) y)
      simpa using h
    simpa [J] using h1.add h2
  · intro a b
    have hinner : ∀ x : ℤ,
        ∑' y : ℤ, (J n x y : ℂ) * wave a x * wave b y =
          (mLaw x : ℂ) * wave a x * char1 mLaw b +
          ((δ n * uVec (sNat n) x : ℝ) : ℂ) * wave a x *
            (((2 * Real.cos ((sNat n : ℝ) * b) - 2 : ℝ) : ℂ)) := by
      intro x
      have h1 : HasSum (fun y : ℤ => ((mLaw x * mLaw y : ℝ) : ℂ) * wave a x * wave b y)
          ((mLaw x : ℂ) * wave a x * char1 mLaw b) := by
        have h1' := (hasSum_mLaw_wave b).mul_left ((mLaw x : ℂ) * wave a x)
        have hf : (fun y : ℤ => ((mLaw x * mLaw y : ℝ) : ℂ) * wave a x * wave b y) =
            fun y : ℤ => (mLaw x : ℂ) * wave a x * ((mLaw y : ℂ) * wave b y) := by
          ext y; push_cast; ring
        rw [hf]; exact h1'
      have h2 : HasSum (fun y : ℤ =>
            ((δ n * uVec (sNat n) x * uVec (sNat n) y : ℝ) : ℂ) * wave a x * wave b y)
          (((δ n * uVec (sNat n) x : ℝ) : ℂ) * wave a x *
            (((2 * Real.cos ((sNat n : ℝ) * b) - 2 : ℝ) : ℂ))) := by
        have h2' := (hasSum_uVec_wave (sNat n) hs_pos b).mul_left
          (((δ n * uVec (sNat n) x : ℝ) : ℂ) * wave a x)
        have hf : (fun y : ℤ =>
            ((δ n * uVec (sNat n) x * uVec (sNat n) y : ℝ) : ℂ) * wave a x * wave b y) =
            fun y : ℤ => ((δ n * uVec (sNat n) x : ℝ) : ℂ) * wave a x *
              ((uVec (sNat n) y : ℂ) * wave b y) := by
          ext y; push_cast; ring
        rw [hf]; exact h2'
      have hsum := h1.add h2
      have hfun : (fun y : ℤ => (J n x y : ℂ) * wave a x * wave b y) =
          fun y => ((mLaw x * mLaw y : ℝ) : ℂ) * wave a x * wave b y +
            ((δ n * uVec (sNat n) x * uVec (sNat n) y : ℝ) : ℂ) * wave a x * wave b y := by
        ext y; dsimp only [J]; push_cast; ring
      rw [hfun]
      exact hsum.tsum_eq
    have houter : char2 (J n) a b =
        char1 mLaw a * char1 mLaw b +
        ((δ n * (2 * Real.cos ((sNat n : ℝ) * a) - 2) *
          (2 * Real.cos ((sNat n : ℝ) * b) - 2) : ℝ) : ℂ) := by
      unfold char2
      simp_rw [hinner]
      have h1 : HasSum (fun x : ℤ => (mLaw x : ℂ) * wave a x * char1 mLaw b)
          (char1 mLaw a * char1 mLaw b) :=
        (hasSum_mLaw_wave a).mul_right (char1 mLaw b)
      have h2 : HasSum (fun x : ℤ =>
            ((δ n * uVec (sNat n) x : ℝ) : ℂ) * wave a x *
              (((2 * Real.cos ((sNat n : ℝ) * b) - 2 : ℝ) : ℂ)))
          ((δ n * (2 * Real.cos ((sNat n : ℝ) * a) - 2) *
            (2 * Real.cos ((sNat n : ℝ) * b) - 2) : ℝ) : ℂ) := by
        have h2' := ((hasSum_uVec_wave (sNat n) hs_pos a).mul_left (δ n : ℂ)).mul_right
          (((2 * Real.cos ((sNat n : ℝ) * b) - 2 : ℝ) : ℂ))
        have hf : (fun x : ℤ =>
            ((δ n * uVec (sNat n) x : ℝ) : ℂ) * wave a x *
              (((2 * Real.cos ((sNat n : ℝ) * b) - 2 : ℝ) : ℂ))) =
            fun x : ℤ => (δ n : ℂ) * ((uVec (sNat n) x : ℂ) * wave a x) *
              (((2 * Real.cos ((sNat n : ℝ) * b) - 2 : ℝ) : ℂ)) := by
          ext x; rw [Complex.ofReal_mul]; ring
        have hval : ((δ n * (2 * Real.cos ((sNat n : ℝ) * a) - 2) *
              (2 * Real.cos ((sNat n : ℝ) * b) - 2) : ℝ) : ℂ) =
            (δ n : ℂ) * (((2 * Real.cos ((sNat n : ℝ) * a) - 2 : ℝ) : ℂ)) *
              (((2 * Real.cos ((sNat n : ℝ) * b) - 2 : ℝ) : ℂ)) := by
          rw [Complex.ofReal_mul, Complex.ofReal_mul]
        rw [hf, hval]
        exact h2'
      exact (h1.add h2).tsum_eq
    let ca := char1Real a
    let cb := char1Real b
    have hca : (1 : ℝ) / 2 ≤ ca := char1Real_ge_half a
    have hcb : (1 : ℝ) / 2 ≤ cb := char1Real_ge_half b
    have hcacb : (1 : ℝ) / 4 ≤ ca * cb := by nlinarith
    have hcacb_pos : 0 < ca * cb := by linarith
    let facA := 2 * Real.cos ((sNat n : ℝ) * a) - 2
    let facB := 2 * Real.cos ((sNat n : ℝ) * b) - 2
    have hfacA : -4 ≤ facA ∧ facA ≤ 0 := by
      dsimp only [facA]
      exact ⟨by linarith [Real.neg_one_le_cos ((sNat n : ℝ) * a)],
             by linarith [Real.cos_le_one ((sNat n : ℝ) * a)]⟩
    have hfacB : -4 ≤ facB ∧ facB ≤ 0 := by
      dsimp only [facB]
      exact ⟨by linarith [Real.neg_one_le_cos ((sNat n : ℝ) * b)],
             by linarith [Real.cos_le_one ((sNat n : ℝ) * b)]⟩
    have hfac_prod : 0 ≤ facA * facB ∧ facA * facB ≤ 16 := by
      constructor <;> nlinarith
    let Q := δ n * (facA * facB) / (ca * cb)
    have hQ_nonneg : 0 ≤ Q := by
      dsimp only [Q]
      exact div_nonneg (mul_nonneg hδ_pos.le hfac_prod.1) hcacb_pos.le
    have hQ_le : Q ≤ err n := by
      have h1 : Q ≤ 64 * δ n := by
        dsimp only [Q]
        rw [div_le_iff₀ hcacb_pos]
        nlinarith
      have h2 : 64 * δ n = 3 * (1 / 2 : ℝ) ^ (sNat n) := by
        dsimp only [δ]; rw [hm_s]; ring
      have h3 : 3 * (1 / 2 : ℝ) ^ (sNat n) < err n := by
        have hpow : (0 : ℝ) < (2 : ℝ) ^ (sNat n) := by positivity
        have hinv : (1 / 2 : ℝ) ^ (sNat n) = ((2 : ℝ) ^ (sNat n))⁻¹ := by
          rw [one_div, inv_pow]
        rw [hinv, ← div_eq_mul_inv, div_lt_iff₀ hpow]
        have hmul := (div_lt_iff₀ (herr n)).mp (hs_err n)
        linarith
      linarith
    refine ⟨Real.log (1 + Q), ?_, ?_⟩
    · have hz0 : 0 ≤ Real.log (1 + Q) := Real.log_nonneg (by linarith)
      have hz1 : Real.log (1 + Q) ≤ Q := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + Q)
        linarith
      rw [abs_of_nonneg hz0]
      linarith
    · rw [houter, char1_mLaw_eq_real a, char1_mLaw_eq_real b, Real.exp_log (by linarith)]
      change ((ca : ℂ) * (cb : ℂ) + ((δ n * facA * facB : ℝ) : ℂ)) =
        (ca : ℂ) * (cb : ℂ) * ((1 + Q : ℝ) : ℂ)
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul]
      congr 1
      dsimp only [Q]
      field_simp [hcacb_pos.ne']
  · dsimp only [J]
    have hus : uVec (sNat n) (sNat n : ℤ) = 1 := by simp [uVec]
    rw [hus]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (sNat n) := by positivity
    have hamp_lt : amp n * mLaw (sNat n : ℤ) < 3 / 8 := by
      rw [hm_s]
      have hinv : (1 / 2 : ℝ) ^ (sNat n) = ((2 : ℝ) ^ (sNat n))⁻¹ := by
        rw [one_div, inv_pow]
      rw [hinv]
      have hmul : amp n < 3 * (2 : ℝ) ^ (sNat n) := by linarith [hs_amp n]
      have hdiv : amp n / (2 : ℝ) ^ (sNat n) < 3 := (div_lt_iff₀ hpow).mpr hmul
      have heq : amp n * (1 / 8 * ((2 : ℝ) ^ (sNat n))⁻¹) =
          (1 / 8) * (amp n / (2 : ℝ) ^ (sNat n)) := by
        rw [div_eq_mul_inv]; ring
      rw [heq]
      linarith
    have hmul_s : amp n * mLaw (sNat n : ℤ) ^ 2 < δ n := by
      dsimp only [δ]
      have := mul_lt_mul_of_pos_right hamp_lt hm_s_pos
      linarith [show amp n * mLaw (sNat n : ℤ) * mLaw (sNat n : ℤ) =
          amp n * mLaw (sNat n : ℤ) ^ 2 by ring]
    nlinarith [sq_nonneg (mLaw (sNat n : ℤ))]
