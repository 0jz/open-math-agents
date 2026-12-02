import OMAStatements.S_mo_169091
import Mathlib

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_169091.main := by
  intro X V _ _ _ _ _ _ T C hT_inj hC_closed hC_cone hinter
  rw [← closure_subset_iff_isClosed]
  intro w hw
  set f : WeakDual ℝ X × V → WeakDual ℝ X := fun p => p.1 + T p.2
  set S : Set (WeakDual ℝ X × V) := {p | p.1 ∈ C}
  have himg : f '' S = C + Set.range T := by
    ext y
    constructor
    · rintro ⟨⟨c, v⟩, hc, rfl⟩
      exact ⟨c, hc, T v, ⟨v, rfl⟩, rfl⟩
    · rintro ⟨c, hc, _, ⟨v, rfl⟩, rfl⟩
      exact ⟨(c, v), hc, rfl⟩
  rw [← himg] at hw ⊢
  rw [mem_closure_iff_clusterPt] at hw
  have hne : Filter.NeBot (Filter.comap f (nhds w) ⊓ Filter.principal S) := by
    rw [Filter.neBot_iff]
    intro hbot
    apply hw.ne
    rw [← Filter.empty_mem_iff_bot, Filter.mem_inf_principal] at hbot ⊢
    rcases Filter.mem_comap.mp hbot with ⟨U, hU, hsub⟩
    exact Filter.mem_of_superset hU fun y hy hyS => by
      rcases hyS with ⟨p, hpS, rfl⟩
      exact hsub hy hpS
  obtain ⟨𝒰, h𝒰_le⟩ := Ultrafilter.exists_le (Filter.comap f (nhds w) ⊓ Filter.principal S)
  have h𝒰_f : Filter.Tendsto f (𝒰 : Filter (WeakDual ℝ X × V)) (nhds w) :=
    Filter.tendsto_iff_comap.mpr (le_trans h𝒰_le inf_le_left)
  have h𝒰_S : S ∈ (𝒰 : Filter (WeakDual ℝ X × V)) :=
    Filter.le_principal_iff.mp (le_trans h𝒰_le inf_le_right)
  by_cases hbdd : ∃ R : ℝ, {p : WeakDual ℝ X × V | ‖p.2‖ ≤ R} ∈ (𝒰 : Filter (WeakDual ℝ X × V))
  · obtain ⟨R, hR⟩ := hbdd
    have hcomp : IsCompact (Metric.closedBall (0 : V) R) := isCompact_closedBall 0 R
    have hmem_ball : (𝒰.map Prod.snd : Filter V) ≤ Filter.principal (Metric.closedBall (0 : V) R) := by
      rw [Filter.le_principal_iff]
      change {p : WeakDual ℝ X × V | p.2 ∈ Metric.closedBall (0 : V) R} ∈ (𝒰 : Filter _)
      refine Filter.mem_of_superset hR fun p hp => ?_
      simpa [Metric.mem_closedBall, dist_zero_right] using hp
    obtain ⟨v, _, hv⟩ := hcomp.ultrafilter_le_nhds (𝒰.map Prod.snd) hmem_ball
    have h𝒰_v : Filter.Tendsto Prod.snd (𝒰 : Filter (WeakDual ℝ X × V)) (nhds v) := hv
    have h𝒰_Tv : Filter.Tendsto (fun p => T p.2) (𝒰 : Filter (WeakDual ℝ X × V)) (nhds (T v)) :=
      (T.continuous.tendsto v).comp h𝒰_v
    have h𝒰_c : Filter.Tendsto Prod.fst (𝒰 : Filter (WeakDual ℝ X × V)) (nhds (w - T v)) := by
      have hsub := h𝒰_f.sub h𝒰_Tv
      have heq : (fun p : WeakDual ℝ X × V => f p - T p.2) = Prod.fst := by
        funext p; simp [f]
      rwa [heq] at hsub
    have hmemC : w - T v ∈ C := hC_closed.mem_of_tendsto h𝒰_c h𝒰_S
    exact ⟨(w - T v, v), hmemC, by simp [f]⟩
  · have htop : Filter.Tendsto (fun p : WeakDual ℝ X × V => ‖p.2‖)
        (𝒰 : Filter (WeakDual ℝ X × V)) Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro R
      have hnot : {p : WeakDual ℝ X × V | ‖p.2‖ ≤ R} ∉ (𝒰 : Filter (WeakDual ℝ X × V)) :=
        fun h => hbdd ⟨R, h⟩
      have hcompl : {p : WeakDual ℝ X × V | ‖p.2‖ ≤ R}ᶜ ∈ (𝒰 : Filter (WeakDual ℝ X × V)) :=
        𝒰.compl_mem_iff_notMem.mpr hnot
      refine Filter.mem_of_superset hcompl fun p hp => ?_
      have hp' : ¬ ‖p.2‖ ≤ R := hp
      exact le_of_lt (lt_of_not_ge hp')
    have hpos_mem : {p : WeakDual ℝ X × V | 0 < ‖p.2‖} ∈ (𝒰 : Filter (WeakDual ℝ X × V)) :=
      htop.eventually (Filter.eventually_gt_atTop 0)
    set u : WeakDual ℝ X × V → V := fun p => ‖p.2‖⁻¹ • p.2
    have hsphere_mem : (𝒰.map u : Filter V) ≤ Filter.principal (Metric.sphere (0 : V) 1) := by
      rw [Filter.le_principal_iff]
      change {p : WeakDual ℝ X × V | u p ∈ Metric.sphere (0 : V) 1} ∈ (𝒰 : Filter _)
      refine Filter.mem_of_superset hpos_mem fun p hp => ?_
      simp only [Set.mem_setOf_eq, Metric.mem_sphere, dist_zero_right, u, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hp))]
      exact inv_mul_cancel₀ (ne_of_gt hp)
    have hcomp_sph : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
    obtain ⟨v₀, hv₀_sph, hv₀⟩ := hcomp_sph.ultrafilter_le_nhds (𝒰.map u) hsphere_mem
    have hv₀_norm : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv₀_sph
    have h𝒰_inv : Filter.Tendsto (fun p : WeakDual ℝ X × V => ‖p.2‖⁻¹)
        (𝒰 : Filter (WeakDual ℝ X × V)) (nhds 0) :=
      tendsto_inv_atTop_zero.comp htop
    have h𝒰_smul_f : Filter.Tendsto (fun p : WeakDual ℝ X × V => ‖p.2‖⁻¹ • f p)
        (𝒰 : Filter (WeakDual ℝ X × V)) (nhds 0) := by
      simpa using h𝒰_inv.smul h𝒰_f
    have h𝒰_Tu : Filter.Tendsto (fun p : WeakDual ℝ X × V => T (u p))
        (𝒰 : Filter (WeakDual ℝ X × V)) (nhds (T v₀)) :=
      (T.continuous.tendsto v₀).comp hv₀
    have h𝒰_scaled_c : Filter.Tendsto (fun p : WeakDual ℝ X × V => ‖p.2‖⁻¹ • p.1)
        (𝒰 : Filter (WeakDual ℝ X × V)) (nhds (T (-v₀))) := by
      have hsub := h𝒰_smul_f.sub h𝒰_Tu
      have heq : (fun p : WeakDual ℝ X × V => ‖p.2‖⁻¹ • f p - T (u p)) =
          fun p => ‖p.2‖⁻¹ • p.1 := by
        funext p
        simp [f, u, smul_add, map_smul]
      rw [heq, zero_sub, ← map_neg] at hsub
      exact hsub
    have hmem_cone : {p : WeakDual ℝ X × V | ‖p.2‖⁻¹ • p.1 ∈ C} ∈
        (𝒰 : Filter (WeakDual ℝ X × V)) :=
      Filter.mem_of_superset (Filter.inter_mem hpos_mem h𝒰_S) fun p ⟨hp, hc⟩ =>
        hC_cone ‖p.2‖⁻¹ (inv_pos.mpr hp) p.1 hc
    have hTv0_C : T (-v₀) ∈ C := hC_closed.mem_of_tendsto h𝒰_scaled_c hmem_cone
    have hTv0_zero : T (-v₀) = 0 := hinter (T (-v₀)) hTv0_C ⟨-v₀, rfl⟩
    have hv0_zero : v₀ = 0 := neg_eq_zero.mp (hT_inj (by simpa using hTv0_zero))
    rw [hv0_zero, norm_zero] at hv₀_norm
    norm_num at hv₀_norm
