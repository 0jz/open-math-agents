import OMAStatements.S_mo_497372
import Mathlib

namespace W221D

noncomputable def q (z : Fin 2 → ℝ) : ℝ := ∑ i, (z i) ^ 2

noncomputable def ψ (z : Fin 2 → ℝ) : ℝ := 1 - expNegInvGlue (q z)

def A (a b : ℝ) : Set (Fin 2 → ℝ) := {z | a < q z ∧ q z < b}

theorem q_cont : Continuous q := by unfold q; fun_prop

theorem q_nonneg (z : Fin 2 → ℝ) : 0 ≤ q z := by
  unfold q; positivity

theorem q_pos {z : Fin 2 → ℝ} (hz : z ≠ 0) : 0 < q z := by
  unfold q
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  have : 0 < (z i) ^ 2 := by positivity
  calc (0:ℝ) < (z i)^2 := this
    _ ≤ ∑ j, (z j)^2 := Finset.single_le_sum (f := fun j => (z j)^2)
        (fun j _ => by positivity) (Finset.mem_univ i)

theorem q_smul (c : ℝ) (z : Fin 2 → ℝ) : q (c • z) = c ^ 2 * q z := by
  unfold q; simp [mul_pow, Fin.sum_univ_two]; ring

theorem ψ_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := by
  unfold ψ
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q := by unfold q; fun_prop
  exact contDiff_const.sub ((expNegInvGlue.contDiff (n := ⊤)).comp h1)

theorem glue_pos_eq {x : ℝ} (hx : 0 < x) : expNegInvGlue x = Real.exp (-x⁻¹) := by
  simp [expNegInvGlue, not_le.2 hx]

theorem shell_eq (L : ℝ) (hL : 1 < L) :
    OMA.S_mo_497372.shell ψ (1 - Real.exp (-L)) = A (L + Real.log 2)⁻¹ L⁻¹ := by
  have hL0 : 0 < L := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : Real.exp (-(L + Real.log 2)) = Real.exp (-L) / 2 := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num)]; ring
  ext z
  simp only [OMA.S_mo_497372.shell, OMA.S_mo_497372.disk, A, ψ, Set.mem_setOf_eq]
  change (q z < 1 ∧ _) ↔ _
  rcases le_or_gt (q z) 0 with hz | hz
  · rw [expNegInvGlue.zero_of_nonpos hz]
    have : 0 < (L + Real.log 2)⁻¹ := by positivity
    constructor
    · rintro ⟨_, _, h⟩
      have := Real.exp_pos (-L)
      linarith
    · rintro ⟨h, _⟩; linarith
  · rw [glue_pos_eq hz]
    have i1 : Real.exp (-(q z)⁻¹) < Real.exp (-L) ↔ q z < L⁻¹ := by
      rw [Real.exp_lt_exp, neg_lt_neg_iff, lt_inv_comm₀ hL0 hz]
    have i2 : Real.exp (-(L + Real.log 2)) < Real.exp (-(q z)⁻¹) ↔ (L + Real.log 2)⁻¹ < q z := by
      rw [Real.exp_lt_exp, neg_lt_neg_iff, inv_lt_comm₀ hz (by positivity)]
    rw [he] at i2
    have hb : L⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL
    constructor
    · rintro ⟨_, h1, h2⟩
      refine ⟨i2.mp (by linarith), i1.mp (by linarith)⟩
    · rintro ⟨h1, h2⟩
      have := i1.mpr h2
      have := i2.mpr h1
      refine ⟨by linarith, by linarith, by linarith⟩

theorem A_open (a b : ℝ) : IsOpen (A a b) :=
  (isOpen_lt continuous_const q_cont).inter (isOpen_lt q_cont continuous_const)

theorem A_connected {a b : ℝ} (ha : 0 < a) (hab : a < b) : IsConnected (A a b) := by
  have hq0 : q 0 = 0 := by simp [q]
  have hD : IsConnected (Set.Ioo (Real.sqrt a) (Real.sqrt b) ×ˢ ({0}ᶜ : Set (Fin 2 → ℝ))) := by
    refine (isConnected_Ioo (Real.sqrt_lt_sqrt ha.le hab)).prod
      (isConnected_compl_singleton_of_one_lt_rank ?_ 0)
    rw [rank_fin_fun]; norm_num
  let F : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p => (p.1 / Real.sqrt (q p.2)) • p.2
  have hF : ContinuousOn F (Set.Ioo (Real.sqrt a) (Real.sqrt b) ×ˢ ({0}ᶜ : Set (Fin 2 → ℝ))) := by
    have h1 : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => p.1 / Real.sqrt (q p.2))
        (Set.Ioo (Real.sqrt a) (Real.sqrt b) ×ˢ ({0}ᶜ : Set (Fin 2 → ℝ))) := by
      apply continuous_fst.continuousOn.div
        (Real.continuous_sqrt.comp (q_cont.comp continuous_snd)).continuousOn
      intro p hp
      exact (Real.sqrt_pos.mpr (q_pos hp.2)).ne'
    exact h1.smul continuous_snd.continuousOn
  have himg : F '' (Set.Ioo (Real.sqrt a) (Real.sqrt b) ×ˢ ({0}ᶜ : Set (Fin 2 → ℝ))) = A a b := by
    ext y
    constructor
    · rintro ⟨⟨r, z⟩, ⟨⟨hr1, hr2⟩, hz⟩, rfl⟩
      have hqz : 0 < q z := q_pos hz
      have hr : 0 < r := lt_of_le_of_lt (Real.sqrt_nonneg a) hr1
      have hval : q (F (r, z)) = r ^ 2 := by
        simp only [F, q_smul, div_pow, Real.sq_sqrt hqz.le]
        field_simp
      show a < q (F (r, z)) ∧ q (F (r, z)) < b
      rw [hval]
      exact ⟨(Real.sqrt_lt' hr).mp hr1, (Real.lt_sqrt hr.le).mp hr2⟩
    · intro hy
      have hqy : 0 < q y := ha.trans hy.1
      refine ⟨(Real.sqrt (q y), y), ⟨⟨Real.sqrt_lt_sqrt ha.le hy.1, Real.sqrt_lt_sqrt hqy.le hy.2⟩, ?_⟩, ?_⟩
      · intro h0
        have h0' : y = 0 := h0
        rw [h0', hq0] at hqy; exact lt_irrefl _ hqy
      · simp only [F]
        rw [div_self (Real.sqrt_pos.mpr hqy).ne', one_smul]
  rw [← himg]
  exact hD.image F hF

theorem A_closure {a b : ℝ} : closure (A a b) ⊆ {z | a ≤ q z ∧ q z ≤ b} :=
  closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
    ((isClosed_le continuous_const q_cont).inter (isClosed_le q_cont continuous_const))

theorem fderiv_ne {z : Fin 2 → ℝ} (hz : 0 < q z) : fderiv ℝ ψ z ≠ 0 := by
  intro hD
  have hd : HasFDerivAt ψ (fderiv ℝ ψ z) z :=
    (ψ_contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ => t • z) z 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const z
  have h1 := hd.comp_hasDerivAt_of_eq (1:ℝ) hγ (by simp)
  rw [hD] at h1
  have heq : (ψ ∘ fun t : ℝ => t • z) = fun t => 1 - expNegInvGlue (t^2 * q z) :=
    funext fun t => by simp [Function.comp, ψ, q_smul]
  rw [heq] at h1
  set x := q z with hx
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * -(-(x ^ 2)⁻¹)) x :=
    ((hasDerivAt_inv hz.ne').neg).exp
  have hg : HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * -(-(x ^ 2)⁻¹)) ((1:ℝ)^2 * x) := by
    rw [one_pow, one_mul]
    refine he.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz] with y hy
    exact glue_pos_eq hy
  have hs : HasDerivAt (fun t : ℝ => t^2 * x) (2 * x) 1 := by
    simpa using ((hasDerivAt_pow 2 (1:ℝ)).mul_const x)
  have h2 := (hg.comp (1:ℝ) hs).const_sub 1
  have := h1.unique h2
  simp only [ContinuousLinearMap.zero_apply] at this
  have hp : 0 < Real.exp (-x⁻¹) * -(-(x ^ 2)⁻¹) * (2 * x) := by
    have := Real.exp_pos (-x⁻¹); rw [neg_neg]; positivity
  linarith

theorem A_sub_ball {a b : ℝ} (hb : b ≤ 1) : A a b ⊆ Metric.closedBall 0 1 := by
  intro z hz
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h1 : (z i)^2 ≤ q z := Finset.single_le_sum (f := fun j => (z j)^2)
        (fun j _ => by positivity) (Finset.mem_univ i)
  have h2 : (z i)^2 < 1 := by linarith [hz.2]
  rw [Real.norm_eq_abs]
  nlinarith [abs_mul_abs_self (z i), abs_nonneg (z i)]

open Pointwise in
theorem vol_le {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb1 : b ≤ 1) :
    MeasureTheory.volume.real (A a b) ≤ (b - a) * MeasureTheory.volume.real {z | q z < 1} := by
  have hball : ∀ c, c ≤ 1 → {z | q z < c} ⊆ Metric.closedBall (0 : Fin 2 → ℝ) 1 := by
    intro c hc z hz
    have : z ∈ A (-1) 1 := ⟨by linarith [q_nonneg z], by have := hz.out; linarith⟩
    exact A_sub_ball le_rfl this
  have hfin1 : MeasureTheory.volume {z : Fin 2 → ℝ | q z < 1} ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : Fin 2 → ℝ) 1).measure_lt_top.ne
      (MeasureTheory.measure_mono (hball 1 le_rfl))
  have hscale : ∀ c, 0 < c → MeasureTheory.volume.real {z : Fin 2 → ℝ | q z < c} =
      c * MeasureTheory.volume.real {z : Fin 2 → ℝ | q z < 1} := by
    intro c hc
    have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hset : {z : Fin 2 → ℝ | q z < c} = Real.sqrt c • {z : Fin 2 → ℝ | q z < 1} := by
      ext z
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hs]
      simp only [Set.mem_setOf_eq, q_smul, inv_pow, Real.sq_sqrt hc.le]
      rw [inv_mul_lt_iff₀ hc, mul_one]
    rw [hset, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.addHaar_smul, Module.finrank_fin_fun, Real.sq_sqrt hc.le,
      abs_of_pos hc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  have hmeas : MeasurableSet {z : Fin 2 → ℝ | q z < a} :=
    (isOpen_lt q_cont continuous_const).measurableSet
  have hfinb : MeasureTheory.volume {z : Fin 2 → ℝ | q z < b} ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : Fin 2 → ℝ) 1).measure_lt_top.ne
      (MeasureTheory.measure_mono (hball b hb1))
  have hsplit := MeasureTheory.measureReal_inter_add_sdiff (μ := MeasureTheory.volume)
    (s := {z : Fin 2 → ℝ | q z < b}) hmeas hfinb
  have hinter : {z : Fin 2 → ℝ | q z < b} ∩ {z | q z < a} = {z | q z < a} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by linarith, h⟩
  rw [hinter, hscale a ha, hscale b (by linarith)] at hsplit
  have hsub : A a b ⊆ {z : Fin 2 → ℝ | q z < b} \ {z | q z < a} := by
    intro z hz
    exact ⟨hz.2, fun h => absurd (h.out) (not_lt.mpr hz.1.le)⟩
  have hmono := MeasureTheory.measureReal_mono hsub
    (ne_top_of_le_ne_top hfinb (MeasureTheory.measure_mono Set.diff_subset))
  linarith

theorem int_zero {a b : ℝ} (j : Fin 2) : ∫ z in A a b, z j = 0 := by
  have hm : MeasurableSet (A a b) := (A_open a b).measurableSet
  rw [← MeasureTheory.integral_indicator hm]
  have hq : ∀ z, q (-z) = q z := fun z => by simp [q]
  have hodd : ∀ z, (A a b).indicator (fun z : Fin 2 → ℝ => z j) (-z) =
      -((A a b).indicator (fun z : Fin 2 → ℝ => z j) z) := by
    intro z
    by_cases hz : z ∈ A a b
    · have hz' : -z ∈ A a b := by
        show a < q (-z) ∧ q (-z) < b
        rw [hq]; exact hz
      rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]; rfl
    · have hz' : -z ∉ A a b := by
        intro h; apply hz
        show a < q z ∧ q z < b
        rw [← hq]; exact h
      rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz, neg_zero]
  have := MeasureTheory.integral_neg_eq_self ((A a b).indicator (fun z : Fin 2 → ℝ => z j))
    MeasureTheory.volume
  simp only [hodd, MeasureTheory.integral_neg] at this
  linarith

theorem energy_eq (j : Fin 2) (z : Fin 2 → ℝ) : OMA.S_mo_497372.energy (fun z : Fin 2 → ℝ => z j) z = 1 := by
  unfold OMA.S_mo_497372.energy
  have : fderiv ℝ (fun z : Fin 2 → ℝ => z j) z = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).fderiv
  rw [this]
  fin_cases j <;> simp [Fin.sum_univ_two, Pi.single_apply]

end W221D

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497372.main) := by
  intro h
  have hψ0 : W221D.ψ 0 = 1 := by simp [W221D.ψ, W221D.q]
  have hcont : ContinuousOn W221D.ψ (OMA.S_mo_497372.disk 2) :=
    W221D.ψ_contDiff.continuous.continuousOn
  have hsmooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W221D.ψ (OMA.S_mo_497372.disk 2 \ {0}) :=
    W221D.ψ_contDiff.contDiffOn
  have hrange : ∀ z ∈ OMA.S_mo_497372.disk 2, z ≠ 0 → 0 < W221D.ψ z ∧ W221D.ψ z < 1 := by
    intro z hz hz0
    have h1 : 0 < W221D.q z := W221D.q_pos hz0
    have h2 : W221D.q z < 1 := hz
    unfold W221D.ψ
    rw [W221D.glue_pos_eq h1]
    have h3 : 1 < (W221D.q z)⁻¹ := (one_lt_inv₀ h1).mpr h2
    have h4 : Real.exp (-(W221D.q z)⁻¹) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
    have h5 : Real.exp (-1) < 1 := by
      have := Real.exp_lt_exp.mpr (show (-1:ℝ) < 0 by norm_num); simpa using this
    have h6 := Real.exp_pos (-(W221D.q z)⁻¹)
    constructor <;> linarith
  -- parametrize τ by L
  have hτL : ∀ τ ∈ Set.Ioo (9/10 : ℝ) 1, ∃ L : ℝ, 1 < L ∧ τ = 1 - Real.exp (-L) := by
    intro τ hτ
    refine ⟨-Real.log (1 - τ), ?_, ?_⟩
    · have h1 : 0 < 1 - τ := by linarith [hτ.2]
      have h2 : 1 - τ < Real.exp (-1) := by
        have := Real.exp_one_lt_d9
        have h3 : Real.exp (-1) = (Real.exp 1)⁻¹ := by rw [Real.exp_neg]
        rw [h3]
        have h4 : (1:ℝ)/10 < (Real.exp 1)⁻¹ := by
          rw [one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) (by linarith)
        linarith [hτ.1]
      have := (Real.log_lt_iff_lt_exp h1).mpr h2
      linarith
    · rw [neg_neg, Real.exp_log (by linarith [hτ.2])]; ring
  have hshell : ∀ τ ∈ Set.Ioo (9/10 : ℝ) 1, IsConnected (OMA.S_mo_497372.shell W221D.ψ τ) ∧
      closure (OMA.S_mo_497372.shell W221D.ψ τ) ⊆ OMA.S_mo_497372.disk 2 ∧
      ∀ z ∈ frontier (OMA.S_mo_497372.shell W221D.ψ τ), fderiv ℝ W221D.ψ z ≠ 0 := by
    intro τ hτ
    obtain ⟨L, hL, rfl⟩ := hτL τ hτ
    rw [W221D.shell_eq L hL]
    have hL0 : 0 < L := by linarith
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ha : 0 < (L + Real.log 2)⁻¹ := by positivity
    have hab : (L + Real.log 2)⁻¹ < L⁻¹ := inv_strictAnti₀ hL0 (by linarith)
    have hb : L⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL
    refine ⟨W221D.A_connected ha hab, ?_, ?_⟩
    · intro z hz
      have := W221D.A_closure hz
      show W221D.q z < 1
      linarith [this.2]
    · intro z hz
      apply W221D.fderiv_ne
      have := W221D.A_closure (frontier_subset_closure hz)
      linarith [this.1]
  obtain ⟨C, hC, hP⟩ := h 2 le_rfl W221D.ψ hψ0 hcont hsmooth hrange hshell
  set V := MeasureTheory.volume.real {z : Fin 2 → ℝ | W221D.q z < 1} with hV
  have hV0 : 0 ≤ V := MeasureTheory.measureReal_nonneg
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set L : ℝ := 3 + 2 * C * V * Real.log 2 with hLdef
  have hL : 1 < L := by have : 0 ≤ 2 * C * V * Real.log 2 := by positivity
                        linarith
  have hL0 : 0 < L := by linarith
  have hτ : 1 - Real.exp (-L) ∈ Set.Ioo (9/10 : ℝ) 1 := by
    have h1 : Real.exp (-L) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by
      have : 0 ≤ 2 * C * V * Real.log 2 := by positivity
      linarith)
    have h2 : Real.exp (-3) < 1/10 := by
      have h3 : Real.exp (-3) = (Real.exp 1 ^ 3)⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
      rw [h3, one_div]
      apply inv_strictAnti₀ (by norm_num)
      have e := Real.exp_one_gt_d9
      have : (2.7:ℝ)^3 < (Real.exp 1)^3 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      norm_num at this ⊢; linarith
    have h4 := Real.exp_pos (-L)
    constructor <;> linarith
  set a := (L + Real.log 2)⁻¹ with ha_def
  set b := L⁻¹ with hb_def
  have ha : 0 < a := by positivity
  have hab : a < b := inv_strictAnti₀ hL0 (by linarith)
  have hb1 : b ≤ 1 := (inv_lt_one_of_one_lt₀ hL).le
  have hS := W221D.shell_eq L hL
  set S := OMA.S_mo_497372.shell W221D.ψ (1 - Real.exp (-L)) with hSdef
  have hSm : MeasurableSet S := by rw [hS]; exact (W221D.A_open a b).measurableSet
  have hSball : S ⊆ Metric.closedBall 0 1 := by rw [hS]; exact W221D.A_sub_ball hb1
  have hSfin : MeasureTheory.volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : Fin 2 → ℝ) 1).measure_lt_top.ne
      (MeasureTheory.measure_mono hSball)
  have hvolpos : 0 < MeasureTheory.volume.real S := by
    have hne : S.Nonempty := by
      rw [hS]
      have hc : 0 < (a + b) / 2 := by linarith
      refine ⟨fun _ => Real.sqrt ((a + b) / 4), ?_⟩
      have : W221D.q (fun _ => Real.sqrt ((a + b) / 4)) = (a + b) / 2 := by
        simp only [W221D.q, Fin.sum_univ_two]
        rw [Real.sq_sqrt (by linarith)]; ring
      show a < W221D.q _ ∧ W221D.q _ < b
      rw [this]; constructor <;> linarith
    have hopen : IsOpen S := by rw [hS]; exact W221D.A_open a b
    rw [MeasureTheory.measureReal_def]
    exact ENNReal.toReal_pos (hopen.measure_ne_zero MeasureTheory.volume hne) hSfin
  have hvol : MeasureTheory.volume.real S ≤ (b - a) * V := by rw [hS]; exact W221D.vol_le ha hab hb1
  have hint : ∀ j : Fin 2, MeasureTheory.IntegrableOn (fun z : Fin 2 → ℝ => z j) S := fun j =>
    ((continuous_apply j).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set hSball
  have hint2 : ∀ j : Fin 2, MeasureTheory.IntegrableOn (fun z : Fin 2 → ℝ => (z j)^2) S := fun j =>
    (((continuous_apply j).pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set hSball
  have hone : ∀ j : Fin 2, ∫ z in S, (z j)^2 ≤ C * (MeasureTheory.volume.real S) ^ 2 := by
    intro j
    have hen : OMA.S_mo_497372.energy (fun z : Fin 2 → ℝ => z j) = fun _ => 1 :=
      funext (W221D.energy_eq j)
    have key := hP _ hτ (fun z => z j) (contDiff_apply ℝ ℝ j).contDiffOn (hint j) (hint2 j)
      (by rw [hen]; exact MeasureTheory.integrableOn_const hSfin)
    have hmean : OMA.S_mo_497372.mean S (fun z : Fin 2 → ℝ => z j) = 0 := by
      unfold OMA.S_mo_497372.mean; rw [hS, W221D.int_zero j, zero_div]
    rw [hmean, hen] at key
    simp only [sub_zero, MeasureTheory.integral_const, smul_eq_mul, mul_one,
      MeasureTheory.measureReal_restrict_apply_univ] at key
    have h22 : (2 / ((2:ℕ):ℝ)) = 1 := by norm_num
    rw [h22, Real.rpow_one] at key
    nlinarith
  have hsum : a * MeasureTheory.volume.real S ≤ ∫ z in S, W221D.q z := by
    apply MeasureTheory.setIntegral_ge_of_const_le_real hSm hSfin
    · intro z hz; rw [hS] at hz; exact hz.1.le
    · simp only [W221D.q, Fin.sum_univ_two]; exact (hint2 0).add (hint2 1)
  have hsplit : ∫ z in S, W221D.q z = (∫ z in S, (z 0)^2) + ∫ z in S, (z 1)^2 := by
    simp only [W221D.q, Fin.sum_univ_two]
    exact MeasureTheory.integral_add (hint2 0) (hint2 1)
  have h0 := hone 0
  have h1 := hone 1
  have hfin : a ≤ 2 * C * ((b - a) * V) := by
    have : a * MeasureTheory.volume.real S ≤ 2 * C * MeasureTheory.volume.real S * MeasureTheory.volume.real S := by
      nlinarith
    have h2 : a ≤ 2 * C * MeasureTheory.volume.real S := by
      by_contra hc; push Not at hc; nlinarith
    nlinarith
  have hba : b - a = Real.log 2 * (L * (L + Real.log 2))⁻¹ := by
    rw [ha_def, hb_def]; field_simp; ring
  rw [hba, ha_def] at hfin
  have hpos : 0 < L * (L + Real.log 2) := by positivity
  have : L ≤ 2 * C * V * Real.log 2 := by
    have e1 : (L + Real.log 2)⁻¹ * (L * (L + Real.log 2)) = L := by field_simp
    have e2 : 2 * C * (Real.log 2 * (L * (L + Real.log 2))⁻¹ * V) * (L * (L + Real.log 2)) =
        2 * C * V * Real.log 2 := by field_simp
    have := mul_le_mul_of_nonneg_right hfin hpos.le
    rw [e1, e2] at this; exact this
  linarith
