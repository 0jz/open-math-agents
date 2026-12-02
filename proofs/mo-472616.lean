import OMAStatements.S_mo_472616
import Mathlib

namespace OMA.W224D

open MeasureTheory Set Finset


theorem poch_succ (q : ℝ) (n : ℕ) : OMA.S_mo_472616.poch q (n + 1) =
    OMA.S_mo_472616.poch q n * (q + n) := ascPochhammer_succ_eval n q

theorem poch_pos (q : ℝ) (hq : 0 < q) (n : ℕ) : 0 < OMA.S_mo_472616.poch q n :=
  ascPochhammer_pos n q hq

theorem poch_one (n : ℕ) : OMA.S_mo_472616.poch 1 n = n.factorial := ascPochhammer_eval_one ℝ n

theorem ratio (α β q : ℝ) (hα : 0 < α) (hβ : 0 < β) (hq : 1 < q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
      OMA.S_mo_472616.poch α N / OMA.S_mo_472616.poch β N ≤ K * q ^ N := by
  set r : ℕ → ℝ := fun N => OMA.S_mo_472616.poch α N / OMA.S_mo_472616.poch β N with hr
  have rpos : ∀ N, 0 < r N := fun N => div_pos (poch_pos α hα N) (poch_pos β hβ N)
  set J : ℕ := ⌈α / (q - 1)⌉₊
  refine ⟨∑ i ∈ range (J + 1), r i / q ^ i, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => (div_pos (rpos i) (by positivity)).le
  intro N
  show r N ≤ _
  induction N with
  | zero =>
    have h := Finset.single_le_sum (f := fun i => r i / q ^ i)
      (fun i _ => (div_pos (rpos i) (by positivity)).le) (Finset.mem_range.mpr (Nat.succ_pos J))
    simp only [pow_zero, div_one] at h
    simpa using h
  | succ M ih =>
    by_cases hM : M + 1 ≤ J
    · have h := Finset.single_le_sum (f := fun i => r i / q ^ i)
        (fun i _ => (div_pos (rpos i) (by positivity)).le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hM))
      have hqp : 0 < q ^ (M + 1) := by positivity
      rw [div_le_iff₀ hqp] at h
      exact h
    · push Not at hM
      have hJM : (J : ℝ) ≤ M := by exact_mod_cast (Nat.lt_succ_iff.mp hM)
      have hJ : α / (q - 1) ≤ J := Nat.le_ceil _
      have hq1 : 0 < q - 1 := by linarith
      have hαM : α ≤ (q - 1) * M := by
        rw [div_le_iff₀ hq1] at hJ; nlinarith
      have hfac : (α + M) / (β + M) ≤ q := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have : r (M + 1) = r M * ((α + M) / (β + M)) := by
        simp only [hr, poch_succ]
        have := poch_pos β hβ M
        have : 0 < β + M := by positivity
        field_simp
      rw [this, pow_succ, ← mul_assoc]
      exact mul_le_mul ih hfac (by positivity) (le_trans (rpos M).le ih)

theorem gamma_add (b : ℝ) (hb : 0 < b) (m : ℕ) :
    Real.Gamma (b + m) = Real.Gamma b * OMA.S_mo_472616.poch b m := by
  induction m with
  | zero => simp [OMA.S_mo_472616.poch]
  | succ m ih =>
    rw [poch_succ, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih]
    ring

theorem integrand_eq (b : ℝ) (m : ℕ) (s : ℝ) (hs : 0 < s) :
    s ^ (b - 1) * Real.exp (-s) * s ^ m = Real.exp (-s) * s ^ (b + m - 1) := by
  rw [← Real.rpow_natCast, mul_comm (s ^ (b - 1)), mul_assoc, ← Real.rpow_add hs]
  ring_nf

theorem integ (b : ℝ) (hb : 0 < b) (m : ℕ) :
    IntegrableOn (fun s : ℝ => s ^ (b - 1) * Real.exp (-s) * s ^ m) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := b + m) (by positivity)
  refine h.congr_fun (fun s hs => (integrand_eq b m s hs).symm) measurableSet_Ioi

theorem integral_val (b : ℝ) (hb : 0 < b) (m : ℕ) :
    ∫ s in Ioi (0 : ℝ), s ^ (b - 1) * Real.exp (-s) * s ^ m =
      Real.Gamma b * OMA.S_mo_472616.poch b m := by
  rw [← gamma_add b hb m, Real.Gamma_eq_integral (by positivity)]
  exact setIntegral_congr_fun measurableSet_Ioi (fun s hs => integrand_eq b m s hs)

noncomputable def w (a c : ℝ) (m k : ℕ) : ℝ :=
  OMA.S_mo_472616.poch a (m + k) /
    (OMA.S_mo_472616.poch c (m + k) * (m.factorial : ℝ) * (k.factorial : ℝ))

theorem w_nonneg (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (m k : ℕ) : 0 ≤ w a c m k := by
  have := poch_pos a ha (m + k); have := poch_pos c hc (m + k)
  unfold w; positivity

theorem summable_exp (u : ℝ) : Summable fun n : ℕ => u ^ n / (n.factorial : ℝ) :=
  Real.summable_pow_div_factorial u

theorem summable_w (a c u v : ℝ) (ha : 0 < a) (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Summable fun p : ℕ × ℕ => w a c p.1 p.2 * u ^ p.1 * v ^ p.2 := by
  obtain ⟨K, hK, hKb⟩ := ratio a c 2 ha hc one_lt_two
  have hs := ((summable_exp (2 * u)).mul_of_nonneg (summable_exp (2 * v))
    (fun n => by positivity) (fun n => by positivity)).mul_left K
  refine hs.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
  · have := w_nonneg a c ha hc p.1 p.2; positivity
  · have h1 := hKb (p.1 + p.2)
    have hpc := poch_pos c hc (p.1 + p.2)
    rw [div_le_iff₀ hpc] at h1
    have hf1 : (0 : ℝ) < p.1.factorial := by positivity
    have hf2 : (0 : ℝ) < p.2.factorial := by positivity
    unfold w
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have e : K * ((2 * u) ^ p.1 / (p.1.factorial : ℝ) * ((2 * v) ^ p.2 / (p.2.factorial : ℝ))) *
        (OMA.S_mo_472616.poch c (p.1 + p.2) * (p.1.factorial : ℝ) * (p.2.factorial : ℝ)) =
        K * 2 ^ (p.1 + p.2) * OMA.S_mo_472616.poch c (p.1 + p.2) * (u ^ p.1 * v ^ p.2) := by
      field_simp; ring
    rw [e]
    have huv : 0 ≤ u ^ p.1 * v ^ p.2 := by positivity
    calc OMA.S_mo_472616.poch a (p.1 + p.2) * u ^ p.1 * v ^ p.2
        = OMA.S_mo_472616.poch a (p.1 + p.2) * (u ^ p.1 * v ^ p.2) := by ring
      _ ≤ K * 2 ^ (p.1 + p.2) * OMA.S_mo_472616.poch c (p.1 + p.2) * (u ^ p.1 * v ^ p.2) := by
        apply mul_le_mul_of_nonneg_right _ huv
        linarith

theorem hyp_expand (a c u v : ℝ) (ha : 0 < a) (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    OMA.S_mo_472616.hyp1F1 a c (u + v) = ∑' p : ℕ × ℕ, w a c p.1 p.2 * u ^ p.1 * v ^ p.2 := by
  have hh := summable_w a c u v ha hc hu hv
  have e : ∀ n : ℕ, OMA.S_mo_472616.poch a n / OMA.S_mo_472616.poch c n * (u + v) ^ n /
      (n.factorial : ℝ) = ∑ p ∈ antidiagonal n, w a c p.1 p.2 * u ^ p.1 * v ^ p.2 := by
    intro n
    rw [(Commute.all u v).add_pow', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    obtain ⟨i, j⟩ := p
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    subst hp
    simp only
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at hch
    have hpc := poch_pos c hc (i + j)
    have hf1 : (0 : ℝ) < i.factorial := by positivity
    have hf2 : (0 : ℝ) < j.factorial := by positivity
    have hch' : ((i + j).choose i : ℝ) * i.factorial * j.factorial = (i + j).factorial := by
      exact_mod_cast hch
    have hcp : (0 : ℝ) < ((i + j).choose i : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right i j)
    unfold w
    rw [nsmul_eq_mul, ← hch']
    field_simp
  unfold OMA.S_mo_472616.hyp1F1
  simp_rw [e]
  conv_lhs => congr; ext n; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
    (fun p : ℕ × ℕ => w a c p.1 p.2 * u ^ p.1 * v ^ p.2)]
  exact ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hh).tsum_sigma'
    (fun n => (hasSum_fintype _).summable)).symm

theorem phi_term_eq (a b c x y : ℝ) (p : ℕ × ℕ) :
    w a c p.1 p.2 * x ^ p.1 * y ^ p.2 * (Real.Gamma b * OMA.S_mo_472616.poch b p.1) =
      Real.Gamma b * (OMA.S_mo_472616.poch a (p.1 + p.2) * OMA.S_mo_472616.poch b p.1 /
        (OMA.S_mo_472616.poch c (p.1 + p.2) * (Nat.factorial p.1 : ℝ) *
          (Nat.factorial p.2 : ℝ)) * x ^ p.1 * y ^ p.2) := by
  unfold w; ring

theorem summable_phi (a b c x y : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x)
    (hx1 : x < 1) (hy : 0 < y) :
    Summable fun p : ℕ × ℕ => w a c p.1 p.2 * x ^ p.1 * y ^ p.2 * OMA.S_mo_472616.poch b p.1 := by
  set q : ℝ := 1 + (1 - x) / 3 with hq
  have hq1 : 1 < q := by rw [hq]; linarith
  have hqx : q * q * x < 1 := by
    have hd : 0 < (1 - x) / 3 := by linarith
    have h3 : 0 < 3 - 2 * x - (1 - x) / 3 * x := by nlinarith
    rw [hq]; nlinarith [mul_pos hd h3]
  obtain ⟨K1, hK1, hK1b⟩ := ratio a c q ha hc hq1
  obtain ⟨K2, hK2, hK2b⟩ := ratio b 1 q hb one_pos hq1
  have hgeo : Summable fun n : ℕ => (q * q * x) ^ n :=
    summable_geometric_of_lt_one (by positivity) hqx
  have hs := ((hgeo.mul_of_nonneg (summable_exp (q * y))
    (fun n => by positivity) (fun n => by positivity))).mul_left (K1 * K2)
  refine hs.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
  · have := w_nonneg a c ha hc p.1 p.2; have := poch_pos b hb p.1; positivity
  · obtain ⟨m, k⟩ := p
    simp only
    have h1 := hK1b (m + k)
    have h2 := hK2b m
    rw [poch_one] at h2
    have hpc := poch_pos c hc (m + k)
    have hpa := poch_pos a ha (m + k)
    have hpb := poch_pos b hb m
    have hf1 : (0 : ℝ) < m.factorial := by positivity
    have hf2 : (0 : ℝ) < k.factorial := by positivity
    have e1 : w a c m k * x ^ m * y ^ k * OMA.S_mo_472616.poch b m =
        (OMA.S_mo_472616.poch a (m + k) / OMA.S_mo_472616.poch c (m + k)) *
          (OMA.S_mo_472616.poch b m / (m.factorial : ℝ)) * (x ^ m * y ^ k / k.factorial) := by
      unfold w; field_simp
    have e2 : K1 * K2 * ((q * q * x) ^ m * ((q * y) ^ k / (k.factorial : ℝ))) =
        (K1 * q ^ (m + k)) * (K2 * q ^ m) * (x ^ m * y ^ k / k.factorial) := by
      rw [pow_add, mul_pow, mul_pow, mul_pow]; field_simp
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem OMA_main : type_of% @OMA.S_mo_472616.main := by
  intro a b c x y ha hb hc hx hx1 hy
  set F : ℕ × ℕ → ℝ → ℝ := fun p s =>
    w a c p.1 p.2 * x ^ p.1 * y ^ p.2 * (s ^ (b - 1) * Real.exp (-s) * s ^ p.1) with hF
  have hA : ∀ s ∈ Ioi (0 : ℝ), s ^ (b - 1) * Real.exp (-s) *
      OMA.S_mo_472616.hyp1F1 a c (x * s + y) = ∑' p, F p s := by
    intro s hs
    have hs' : (0 : ℝ) < s := hs
    rw [hyp_expand a c (x * s) y ha hc (by positivity) hy.le, ← tsum_mul_left]
    congr 1; ext p
    simp only [hF, mul_pow]; ring
  have hint : ∀ p, ∫ s in Ioi (0 : ℝ), F p s =
      Real.Gamma b * (OMA.S_mo_472616.poch a (p.1 + p.2) * OMA.S_mo_472616.poch b p.1 /
        (OMA.S_mo_472616.poch c (p.1 + p.2) * (Nat.factorial p.1 : ℝ) *
          (Nat.factorial p.2 : ℝ)) * x ^ p.1 * y ^ p.2) := by
    intro p
    simp only [hF]
    rw [integral_const_mul, integral_val b hb p.1, phi_term_eq]
  have hFint : ∀ p, Integrable (F p) (volume.restrict (Ioi (0 : ℝ))) := by
    intro p
    exact (integ b hb p.1).const_mul _
  have hnorm : ∀ p, ∫ s in Ioi (0 : ℝ), ‖F p s‖ = ∫ s in Ioi (0 : ℝ), F p s := by
    intro p
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have hs' : (0 : ℝ) < s := hs
    have := w_nonneg a c ha hc p.1 p.2
    simp only [hF]
    exact Real.norm_of_nonneg (by positivity)
  have hsum : Summable fun p => ∫ s in Ioi (0 : ℝ), ‖F p s‖ := by
    simp_rw [hnorm, hint]
    have := (summable_phi a b c x y ha hb hc hx hx1 hy).mul_left (Real.Gamma b)
    refine this.congr (fun p => ?_)
    rw [← phi_term_eq]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hA,
    ← integral_tsum_of_summable_integral_norm hFint hsum]
  simp_rw [hint]
  rw [tsum_mul_left, OMA.S_mo_472616.humbertPhi1]
  have := Real.Gamma_pos_of_pos hb
  field_simp

end OMA.W224D

theorem OMA.solution : type_of% @OMA.S_mo_472616.main := OMA.W224D.OMA_main
