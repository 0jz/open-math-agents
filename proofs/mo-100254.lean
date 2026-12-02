import OMAStatements.S_mo_100254
import Mathlib

namespace OMA.S_mo_100254

private lemma geom_hasSum_one : HasSum (fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1))) 1 := by
  have h1 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) ((1 - 1 / 2)⁻¹) :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 := h1.mul_left (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
  have hfn : (fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) = fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) :=
    funext fun n => by ring
  rwa [hval, hfn] at h2

private lemma geom_hasSum_mean :
    HasSum (fun n : ℕ => -(n : ℝ) * ((1 / 2 : ℝ) ^ (n + 1))) (-1) := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  have h2 := h1.mul_left (-(1 / 2 : ℝ))
  have hval : -(1 / 2 : ℝ) * ((1 / 2 : ℝ) / (1 - 1 / 2) ^ 2) = -1 := by norm_num
  have hfn : (fun n : ℕ => -(1 / 2 : ℝ) * ((n : ℝ) * (1 / 2 : ℝ) ^ n)) =
      fun n : ℕ => -(n : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := funext fun n => by ring
  rwa [hval, hfn] at h2

private lemma likelihood_mono {p q : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hpq : ∀ n, p n ≤ q n)
    (w : List ℕ) : likelihood p w ≤ likelihood q w := by
  induction w with
  | nil => simp [likelihood]
  | cons a t ih =>
    simp only [likelihood, List.map_cons, List.prod_cons]
    have ht_nonneg : 0 ≤ (t.map p).prod := List.prod_nonneg (by
      intro x hx
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
      exact hp n)
    exact mul_le_mul (hpq a) ih ht_nonneg (le_trans (hp a) (hpq a))

private lemma likelihood_scale (c : ℝ) (p : ℕ → ℝ) (w : List ℕ) :
    likelihood (fun n => c * p n) w = c ^ w.length * likelihood p w := by
  induction w with
  | nil => simp [likelihood]
  | cons a t ih =>
    simp only [likelihood, List.map_cons, List.prod_cons, List.length_cons, pow_succ'] at ih ⊢
    rw [ih]
    ring

private lemma solution_aux :
    ¬ ∃ contribution : List ℕ → ℝ, (∀ w, 0 ≤ contribution w) ∧
      ∀ (p : ℕ → ℝ) (μ : ℝ), UnboundedLaw p μ →
        HasSum (fun w => contribution w * likelihood p w) (Real.exp μ) := by
  rintro ⟨c, hc_nonneg, hlaw⟩
  let p0 : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 1)
  have hp0_pos : ∀ n, 0 < p0 n := fun n => by positivity
  have hp0_law : UnboundedLaw p0 (-1) :=
    ⟨fun n => (hp0_pos n).le, geom_hasSum_one, geom_hasSum_mean, fun N => ⟨N, le_rfl, hp0_pos N⟩⟩
  have hsum0 := hlaw p0 (-1) hp0_law
  have hex_w0 : ∃ w0 : List ℕ, 0 < c w0 * likelihood p0 w0 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ w, c w * likelihood p0 w = 0 := fun w =>
      le_antisymm (hall w) (mul_nonneg (hc_nonneg w) (List.prod_nonneg (by
        intro x hx; obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx; exact (hp0_pos n).le)))
    have h0 : HasSum (fun w => c w * likelihood p0 w) 0 := by
      simp only [hzero]; exact hasSum_zero
    have heq : Real.exp (-1) = 0 := hsum0.unique h0
    exact (Real.exp_pos (-1)).ne' heq
  obtain ⟨w0, hw0_pos⟩ := hex_w0
  let L : ℝ := c w0 * ((1 / 2 : ℝ) ^ w0.length * likelihood p0 w0)
  have hL_pos : 0 < L := by
    have : 0 < (1 / 2 : ℝ) ^ w0.length := by positivity
    dsimp only [L]
    nlinarith
  -- Choose N : ℕ large enough that exp(-1/2 - N/2) < L
  obtain ⟨N, hN⟩ := exists_nat_gt (-2 * Real.log L - 1)
  let pN : ℕ → ℝ := fun n => (1 / 2 : ℝ) * p0 n + if n = N then (1 / 2 : ℝ) else 0
  have hpN_nonneg : ∀ n, 0 ≤ pN n := fun n => by
    dsimp only [pN]
    split_ifs <;> linarith [hp0_pos n]
  have hpN_sum : HasSum pN 1 := by
    have h1 : HasSum (fun n => (1 / 2 : ℝ) * p0 n) (1 / 2) := by
      have h := geom_hasSum_one.mul_left (1 / 2 : ℝ)
      rwa [mul_one] at h
    have h2 : HasSum (fun n : ℕ => if n = N then (1 / 2 : ℝ) else 0) (1 / 2) :=
      hasSum_ite_eq N (1 / 2 : ℝ)
    have h3 := h1.add h2
    have hval : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rwa [hval] at h3
  have hpN_mean : HasSum (fun n : ℕ => -(n : ℝ) * pN n) (-(1 / 2) - (N : ℝ) / 2) := by
    have h1 : HasSum (fun n : ℕ => -(n : ℝ) * ((1 / 2 : ℝ) * p0 n)) (-(1 / 2)) := by
      have h := geom_hasSum_mean.mul_left (1 / 2 : ℝ)
      have hfn : (fun n : ℕ => (1 / 2 : ℝ) * (-(n : ℝ) * (1 / 2 : ℝ) ^ (n + 1))) =
          fun n : ℕ => -(n : ℝ) * ((1 / 2 : ℝ) * p0 n) := funext fun n => by dsimp only [p0]; ring
      have hval : (1 / 2 : ℝ) * (-1 : ℝ) = -(1 / 2) := by norm_num
      rwa [hfn, hval] at h
    have h2 : HasSum (fun n : ℕ => -(n : ℝ) * (if n = N then (1 / 2 : ℝ) else 0)) (-(N : ℝ) / 2) := by
      have hite : (fun n : ℕ => -(n : ℝ) * (if n = N then (1 / 2 : ℝ) else 0)) =
          fun n => if n = N then -(N : ℝ) / 2 else 0 := by
        funext n; split_ifs with h
        · subst h; ring
        · ring
      rw [hite]
      exact hasSum_ite_eq N (-(N : ℝ) / 2)
    have h3 := h1.add h2
    have hfn : (fun n : ℕ => -(n : ℝ) * ((1 / 2 : ℝ) * p0 n) +
        -(n : ℝ) * (if n = N then (1 / 2 : ℝ) else 0)) = fun n : ℕ => -(n : ℝ) * pN n :=
      funext fun n => by dsimp only [pN]; ring
    have hval : -(1 / 2 : ℝ) + -(N : ℝ) / 2 = -(1 / 2) - (N : ℝ) / 2 := by ring
    rwa [hfn, hval] at h3
  have hpN_law : UnboundedLaw pN (-(1 / 2) - (N : ℝ) / 2) :=
    ⟨hpN_nonneg, hpN_sum, hpN_mean, fun M => ⟨M, le_rfl, by
      dsimp only [pN]; split_ifs <;> linarith [hp0_pos M]⟩⟩
  have hsumN := hlaw pN (-(1 / 2) - (N : ℝ) / 2) hpN_law
  have hterm_le : c w0 * likelihood pN w0 ≤ Real.exp (-(1 / 2) - (N : ℝ) / 2) := by
    have hnonneg : ∀ w, 0 ≤ c w * likelihood pN w := fun w =>
      mul_nonneg (hc_nonneg w) (List.prod_nonneg (by
        intro x hx; obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx; exact hpN_nonneg n))
    have hle := hsumN.tsum_eq ▸ Summable.le_tsum hsumN.summable w0 (fun w _ => hnonneg w)
    exact hle
  have hlik_ge : L ≤ c w0 * likelihood pN w0 := by
    have h1 : likelihood (fun n => (1 / 2 : ℝ) * p0 n) w0 ≤ likelihood pN w0 :=
      likelihood_mono (fun n => by linarith [hp0_pos n])
        (fun n => by dsimp only [pN]; split_ifs <;> linarith) w0
    rw [likelihood_scale] at h1
    exact mul_le_mul_of_nonneg_left h1 (hc_nonneg w0)
  have hexp_lt : Real.exp (-(1 / 2) - (N : ℝ) / 2) < L := by
    rw [← Real.exp_log hL_pos]
    exact Real.exp_lt_exp.mpr (by linarith)
  linarith

end OMA.S_mo_100254

theorem OMA.solution : type_of% @OMA.S_mo_100254.main := OMA.S_mo_100254.solution_aux
