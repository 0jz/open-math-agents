import OMAStatements.S_mo_53276
import Mathlib

namespace OMA.W235

open MeasureTheory Filter Topology OMA.S_mo_53276

noncomputable def gg (b : Bool) : ℝ := if b = false then 1 else 0

noncomputable def avg (x : ℤ → Bool) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, gg (x (i : ℤ)))

def SS (c : ℝ) : Set (ℤ → Bool) := {x | Tendsto (fun n => avg x n) atTop (𝓝 c)}

theorem measurable_flip : Measurable S_mo_53276.flip := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_from_top (f := fun b : Bool => !b)).comp (measurable_pi_apply i)

theorem measurable_avg (n : ℕ) : Measurable (fun x : ℤ → Bool => avg x n) := by
  unfold avg
  simp only [smul_eq_mul]
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  exact (measurable_from_top (f := gg)).comp (measurable_pi_apply _)

theorem measurableSet_SS (c : ℝ) : MeasurableSet (SS c) :=
  measurableSet_tendsto (𝓝 c) measurable_avg

theorem tendsto_iff_close (a b : ℕ → ℝ) (h : ∀ n, |a n - b n| ≤ 2) (c : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • a n) atTop (𝓝 c) →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • b n) atTop (𝓝 c) := by
  intro ha
  have hd : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • a n - (n : ℝ)⁻¹ • b n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => 2 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    apply squeeze_zero_norm _ h0
    intro n
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, Nat.abs_cast, mul_comm]
    exact mul_le_mul_of_nonneg_right (h n) (by positivity)
  have := ha.sub hd
  simpa using this

theorem shift_mem (c : ℝ) (y : ℤ → Bool) : shift y ∈ SS c ↔ y ∈ SS c := by
  have hb : ∀ n, |(∑ i ∈ Finset.range n, gg (shift y (i : ℤ))) -
      (∑ i ∈ Finset.range n, gg (y (i : ℤ)))| ≤ 2 := by
    intro n
    have : (∑ i ∈ Finset.range n, gg (shift y (i : ℤ))) -
      (∑ i ∈ Finset.range n, gg (y (i : ℤ))) = gg (y (n : ℤ)) - gg (y ((0 : ℕ) : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      have := Finset.sum_range_sub (fun i : ℕ => gg (y (i : ℤ))) n
      rw [← this]
      apply Finset.sum_congr rfl
      intro i _
      simp [shift]
    rw [this]
    have h1 : ∀ b, 0 ≤ gg b ∧ gg b ≤ 1 := by intro b; cases b <;> simp [gg]
    have := h1 (y n); have := h1 (y ((0 : ℕ) : ℤ))
    rw [abs_le]; constructor <;> linarith
  constructor
  · intro h
    exact tendsto_iff_close _ _ hb c h
  · intro h
    exact tendsto_iff_close _ _ (fun n => by rw [abs_sub_comm]; exact hb n) c h

theorem flip_not_mem (c : ℝ) (hc : c ≠ 1 / 2) (x : ℤ → Bool) (hx : x ∈ SS c) :
    S_mo_53276.flip x ∉ SS c := by
  intro hf
  have e : ∀ n : ℕ, 1 ≤ n → avg (S_mo_53276.flip x) n = 1 - avg x n := by
    intro n hn
    unfold avg
    have : ∀ i : ℕ, gg (S_mo_53276.flip x (i : ℤ)) = 1 - gg (x (i : ℤ)) := by
      intro i; simp only [S_mo_53276.flip]; cases x (i : ℤ) <;> simp [gg]
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      nsmul_eq_mul, mul_one]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  have h2 : Tendsto (fun n => avg (S_mo_53276.flip x) n) atTop (𝓝 (1 - c)) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hx
    apply this.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (e n hn).symm
  have := tendsto_nhds_unique hf h2
  apply hc; linarith

open Classical in
noncomputable def psi (c : ℝ) (x : ℤ → Bool) : ℤ → Bool := if S_mo_53276.flip x ∈ SS c then S_mo_53276.flip x else x

theorem flip_flip (x : ℤ → Bool) : S_mo_53276.flip (S_mo_53276.flip x) = x := by
  funext i; simp [S_mo_53276.flip]

theorem psi_of_mem (c : ℝ) (hc : c ≠ 1 / 2) (x : ℤ → Bool) (hx : x ∈ SS c) : psi c x = x := by
  unfold psi; rw [if_neg (flip_not_mem c hc x hx)]

theorem psi_flip_of_mem (c : ℝ) (x : ℤ → Bool) (hx : x ∈ SS c) : psi c (S_mo_53276.flip x) = x := by
  unfold psi; rw [flip_flip, if_pos hx]

theorem coin_prob (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (coin p) := by
  constructor
  simp only [coin, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

theorem ae_mem (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : ∀ᵐ x ∂bern p, x ∈ SS p := by
  have := coin_prob p h0 h1
  let X : ℕ → (ℤ → Bool) → ℝ := fun n ω => gg (ω (n : ℤ))
  have hmX : ∀ n, Measurable (X n) := fun n =>
    (measurable_from_top (f := gg)).comp (measurable_pi_apply _)
  have hind : ProbabilityTheory.iIndepFun (fun (i : ℤ) (ω : ℤ → Bool) => gg (ω i)) (bern p) :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ => gg) (fun _ => measurable_from_top)
  have hpair : Pairwise (fun i j => ProbabilityTheory.IndepFun (X i) (X j) (bern p)) := by
    intro i j hij
    exact hind.indepFun (by exact_mod_cast hij)
  have hmap : ∀ n : ℕ, Measure.map (X n) (bern p) = Measure.map gg (coin p) := by
    intro n
    have : X n = gg ∘ (fun ω : ℤ → Bool => ω (n : ℤ)) := rfl
    rw [this, ← Measure.map_map measurable_from_top (measurable_pi_apply _)]
    unfold bern
    rw [Measure.infinitePi_map_eval]
  have hident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) (bern p) (bern p) := by
    intro i
    exact ⟨(hmX i).aemeasurable, (hmX 0).aemeasurable, by rw [hmap, hmap]⟩
  have hint : Integrable (X 0) (bern p) := by
    have : IsProbabilityMeasure (bern p) := by unfold bern; infer_instance
    apply Integrable.of_bound (hmX 0).aestronglyMeasurable 1
    filter_upwards with ω
    simp only [X]; cases ω ((0 : ℕ) : ℤ) <;> simp [gg]
  have hE : ∫ ω, X 0 ω ∂(bern p) = p := by
    have : ∫ ω, X 0 ω ∂(bern p) = ∫ b, gg b ∂(Measure.map (fun ω : ℤ → Bool => ω ((0 : ℕ) : ℤ)) (bern p)) :=
      by
        show ∫ ω, gg (ω ((0 : ℕ) : ℤ)) ∂(bern p) = _
        exact (integral_map (f := gg) (measurable_pi_apply (X := fun _ : ℤ => Bool) ((0 : ℕ) : ℤ)).aemeasurable
          AEStronglyMeasurable.of_discrete).symm
    rw [this]
    unfold bern
    rw [Measure.infinitePi_map_eval, integral_fintype Integrable.of_finite]
    simp [gg, coin, Measure.real, ENNReal.toReal_ofReal h0]
  have := ProbabilityTheory.strong_law_ae X hint hpair hident
  rw [hE] at this
  filter_upwards [this] with ω hω
  exact hω

end OMA.W235

open MeasureTheory OMA.S_mo_53276 OMA.W235 in
theorem OMA.solution : type_of% @OMA.S_mo_53276.main := by
  intro p h0 h1 hp
  have hae := ae_mem p h0 h1
  refine ⟨psi p, ?_, ?_, ?_, ?_, ?_⟩
  · unfold psi
    exact Measurable.ite ((measurableSet_SS p).preimage measurable_flip) measurable_flip measurable_id
  · intro x
    have hc : S_mo_53276.flip (shift x) = shift (S_mo_53276.flip x) := rfl
    unfold psi
    rw [hc, shift_mem]
    split_ifs <;> rfl
  · have : psi p =ᵐ[bern p] id := by
      filter_upwards [hae] with x hx
      exact psi_of_mem p hp x hx
    rw [Measure.map_congr this, Measure.map_id]
  · filter_upwards [hae] with x hx
    refine ⟨0, 0, le_rfl, ?_⟩
    filter_upwards [hae] with x' hx' hag
    rw [psi_of_mem p hp x hx, psi_of_mem p hp x' hx']
    exact hag 0 le_rfl le_rfl
  · filter_upwards [hae] with x hx
    rw [psi_of_mem p hp x hx, psi_flip_of_mem p x hx]
