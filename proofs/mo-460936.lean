import OMAStatements.S_mo_460936
import Mathlib

namespace OMA.W257

open OMA.S_mo_460936 in
theorem rem_const (c : ℂ) (n : ℕ) (z : ℂ) :
    remainder (fun _ => c) (PowerSeries.C c) n z = if n = 0 then c else 0 := by
  unfold remainder
  cases n with
  | zero => simp
  | succ m => simp [PowerSeries.trunc_C]

open OMA.S_mo_460936 in
noncomputable def st (a b : ℝ) (c : ℂ) : Stage a b 1 where
  f := fun _ => c
  series := PowerSeries.C c
  holo := differentiableOn_const _
  asymptotic := by
    intro n w
    refine ⟨‖c‖, fun z _ => ?_⟩
    rw [rem_const]
    split_ifs <;> simp

open OMA.S_mo_460936 Filter Topology in
theorem tend (a b : ℝ) :
    Tendsto (fun k : ℕ => st a b ((1 : ℂ) / ((k : ℂ) + 1))) atTop
      (@nhds _ (stageTopology a b 1) (st a b 0)) := by
  have hlim : Tendsto (fun k : ℕ => (1 : ℂ) / ((k : ℂ) + 1)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h
    simpa [Function.comp_def] using h2
  unfold stageTopology
  simp only [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff]
  intro n w
  rw [UniformFun.tendsto_iff_tendstoUniformly]
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h1 := (Metric.tendsto_nhds.mp hlim) ε hε
  filter_upwards [h1] with k hk z
  simp only [Function.comp_def, UniformFun.toFun_ofFun, st, rem_const]
  split_ifs
  · simpa [dist_comm] using hk
  · simpa using hε

open OMA.S_mo_460936 Filter Topology in
theorem aux : ∀ a b : ℝ, a < b → b - a ≤ 2 * Real.pi →
    ¬ @Continuous _ _ (germTopology a b)
      (Ideal.span {(PowerSeries.X : PowerSeries ℂ)}).adicTopology (@taylor a b) := by
  intro a b _ _ hc
  unfold germTopology at hc
  rw [continuous_iSup_dom] at hc
  have hc1 := hc 1
  rw [continuous_iSup_dom] at hc1
  have hc2 := hc1 one_pos
  rw [continuous_coinduced_dom] at hc2
  have ht := (@Continuous.tendsto _ _ (stageTopology a b 1)
    (Ideal.span {(PowerSeries.X : PowerSeries ℂ)}).adicTopology _ hc2 (st a b 0)).comp (tend a b)
  have h0 : (taylor ∘ toGerm (a := a) (b := b) one_pos) (st a b 0) = 0 := by
    simp [taylor, toGerm, germPair, st]
  rw [h0] at ht
  have hU : ((Ideal.span {(PowerSeries.X : PowerSeries ℂ)} ^ 1 : Ideal (PowerSeries ℂ)) :
      Set (PowerSeries ℂ)) ∈ @nhds _ (Ideal.span {(PowerSeries.X : PowerSeries ℂ)}).adicTopology 0 :=
    (Ideal.hasBasis_nhds_zero_adic _).mem_of_mem (i := 1) trivial
  have hev : ∀ᶠ k : ℕ in atTop, ((taylor ∘ toGerm (a := a) (b := b) one_pos) ∘
      fun k : ℕ => st a b ((1 : ℂ) / ((k : ℂ) + 1))) k ∈
      ((Ideal.span {(PowerSeries.X : PowerSeries ℂ)} ^ 1 : Ideal (PowerSeries ℂ)) :
      Set (PowerSeries ℂ)) := ht hU
  obtain ⟨k, hk1⟩ := hev.exists
  simp only [Function.comp_def, Set.mem_preimage, pow_one, SetLike.mem_coe,
    Ideal.mem_span_singleton, taylor, toGerm, germPair, st, PowerSeries.X_dvd_iff] at hk1
  have hne : (1 : ℂ) / ((k : ℂ) + 1) ≠ 0 := by
    have : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
    exact one_div_ne_zero this
  exact hne (by simpa using hk1)

end OMA.W257

theorem OMA.solution : type_of% @OMA.S_mo_460936.main := OMA.W257.aux
