import OMAStatements.S_mo_179128
import Mathlib

namespace OMA.W214

open Filter Topology in
theorem key.{u} (K : Type u) [NormedField K] [CharZero K] [CompleteSpace K]
    (hq : ∀ q : ℚ, ‖(q : K)‖ = ‖(q : ℝ)‖) :
    ∃ s : K, s ^ 2 = 2 ∧ ‖1 + s‖ = 1 + Real.sqrt 2 := by
  have hex : ∀ n : ℕ, ∃ q : ℚ, Real.sqrt 2 < (q : ℝ) ∧ (q : ℝ) < Real.sqrt 2 + 1 / ((n : ℝ) + 1) := by
    intro n
    apply exists_rat_btwn
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose q hq1 hq2 using hex
  have hlim : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 (Real.sqrt 2)) := by
    have h1 : Tendsto (fun n : ℕ => Real.sqrt 2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (Real.sqrt 2 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun n => (hq1 n).le) (fun n => (hq2 n).le)
  have hcau : CauchySeq (fun n => (q n : K)) := by
    rw [Metric.cauchySeq_iff]
    have hc := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hc
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have := hN m hm n hn
    rw [dist_eq_norm] at this ⊢
    rw [← Rat.cast_sub, hq, Rat.cast_sub]
    exact this
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨s, ?_, ?_⟩
  · have h2 : Tendsto (fun n => (q n : K) ^ 2) atTop (𝓝 2) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have e : ∀ n, ‖(q n : K) ^ 2 - 2‖ = ‖(q n : ℝ) ^ 2 - 2‖ := by
        intro n
        have := hq ((q n) ^ 2 - 2)
        push_cast at this
        exact this
      simp_rw [e]
      have h3 : Tendsto (fun n => (q n : ℝ) ^ 2 - 2) atTop (𝓝 ((Real.sqrt 2) ^ 2 - 2)) :=
        (hlim.pow 2).sub tendsto_const_nhds
      rw [Real.sq_sqrt (by norm_num)] at h3
      simpa using h3.norm
    exact tendsto_nhds_unique (hs.pow 2) h2
  · have h2 : Tendsto (fun n => ‖1 + (q n : K)‖) atTop (𝓝 ‖1 + s‖) :=
      (tendsto_const_nhds.add hs).norm
    have e : ∀ n, ‖1 + (q n : K)‖ = ‖1 + (q n : ℝ)‖ := by
      intro n
      have := hq (1 + q n)
      push_cast at this
      exact this
    simp_rw [e] at h2
    have h3 : Tendsto (fun n => ‖1 + (q n : ℝ)‖) atTop (𝓝 ‖1 + Real.sqrt 2‖) :=
      (tendsto_const_nhds.add hlim).norm
    have h4 := tendsto_nhds_unique h2 h3
    rw [h4, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem integral_le.{u} {K : Type u} [Field K] (w : AbsoluteValue K ℝ)
    (hult : ∀ x y : K, w (x + y) ≤ max (w x) (w y)) (a z : K) (ha : w a ≤ 1)
    (hz : z ^ 2 = a * z + 1) : w z ≤ 1 := by
  by_contra hcon
  rw [not_le] at hcon
  have h1 : w z ^ 2 = w (a * z + 1) := by rw [← hz, map_pow]
  have h2 := hult (a * z) 1
  rw [map_mul, map_one] at h2
  have h3 : w a * w z ≤ w z := by nlinarith [w.nonneg z]
  have h4 : max (w a * w z) 1 ≤ w z := max_le h3 hcon.le
  nlinarith

theorem aux.{u} :
    ¬ ∃ (K : Type u) (hK : NormedField K),
      letI : NormedField K := hK
      ∃ h₀ : CharZero K,
        letI : CharZero K := h₀
        ∃ v : {p : ℕ // Nat.Prime p} → AbsoluteValue K ℝ,
          CompleteSpace K ∧
          (∀ q : ℚ, ‖(q : K)‖ = ‖(q : ℝ)‖) ∧
          (∀ (p : {p : ℕ // Nat.Prime p}) (q : ℚ),
            letI : Fact (Nat.Prime p.val) := ⟨p.property⟩
            v p (q : K) = ‖(q : Padic p.val)‖) ∧
          (∀ p (x y : K), v p (x + y) ≤ max (v p x) (v p y)) ∧
          (∀ p (s : ℕ → K),
            (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
              v p (s m - s n) < ε) →
            ∃ a : K, Filter.Tendsto (fun n => v p (s n - a)) Filter.atTop (nhds 0)) ∧
          (∀ x : K, x ≠ 0 → HasProd (fun p => v p x) (‖x‖⁻¹)) := by
  intro h
  obtain ⟨K, hK, h0, v, hc, hq, hv, hult, -, hprod⟩ := h
  obtain ⟨s, hs2, hsn⟩ := key K hq
  have hsq : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hx0 : (1 + s : K) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hsn
    linarith
  have hv2 : ∀ p, v p 2 ≤ 1 := by
    intro p
    have : Fact (Nat.Prime p.val) := ⟨p.property⟩
    have h1 := hv p 2
    have h2 := Padic.norm_int_le_one (p := p.val) 2
    push_cast at h1 h2
    rw [h1]
    exact h2
  have hone : ∀ p, v p (1 + s) = 1 := by
    intro p
    have h1 : v p (1 + s) ≤ 1 :=
      integral_le (v p) (hult p) 2 (1 + s) (hv2 p) (by linear_combination hs2)
    have h2 : v p (s - 1) ≤ 1 :=
      integral_le (v p) (hult p) (-2) (s - 1) (by rw [map_neg_eq_map]; exact hv2 p)
        (by linear_combination hs2)
    have h3 : v p (1 + s) * v p (s - 1) = 1 := by
      rw [← map_mul, ← map_one (v p)]
      congr 1
      linear_combination hs2
    nlinarith [(v p).nonneg (1 + s), (v p).nonneg (s - 1)]
  have hp := hprod (1 + s) hx0
  simp_rw [hone] at hp
  have := hp.unique hasProd_one
  rw [hsn] at this
  have h5 : (1 + Real.sqrt 2) = 1 := by
    rw [← inv_inv (1 + Real.sqrt 2), this, inv_one]
  linarith

end OMA.W214

theorem OMA.solution : type_of% @OMA.S_mo_179128.main := OMA.W214.aux
