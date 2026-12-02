import OMAStatements.S_mo_208008
import Mathlib

namespace OMA.S_mo_208008

open Filter Topology

lemma w_rank : 1 < Module.rank ℝ Plane := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

lemma w_sphere_ivt (x : Plane) {ρ : ℝ} (hρ : 0 ≤ ρ) (f : Plane → ℝ) (hf : Continuous f)
    (a b : Plane) (ha : a ∈ Metric.sphere x ρ) (hb : b ∈ Metric.sphere x ρ) (v : ℝ)
    (hv1 : f a ≤ v) (hv2 : v ≤ f b) : ∃ w ∈ Metric.sphere x ρ, f w = v := by
  have := (isConnected_sphere w_rank x hρ).isPreconnected.intermediate_value ha hb
    hf.continuousOn ⟨hv1, hv2⟩
  obtain ⟨w, hw, hwv⟩ := this
  exact ⟨w, hw, hwv⟩

lemma w_norm_smul (t : ℝ) (w : Plane) : ‖t • w‖ = |t| * ‖w‖ := by
  rw [norm_smul, Real.norm_eq_abs]

lemma w_inter_fin {p y : Plane} (h : p ≠ y) (N : ℝ) :
    (Metric.sphere p N ∩ Metric.sphere y N).Finite := by
  by_cases h1 : (Metric.sphere p N ∩ Metric.sphere y N).Nonempty
  · obtain ⟨a, ha⟩ := h1
    by_cases h2 : ((Metric.sphere p N ∩ Metric.sphere y N) \ {a}).Nonempty
    · obtain ⟨b, hb, hba⟩ := h2
      have hba' : a ≠ b := fun e => hba (by simp [e])
      apply (Set.toFinite ({a, b} : Set Plane)).subset
      intro z hz
      have := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
        finrank_euclideanSpace_fin h hba' ha.1 hb.1 hz.1 ha.2 hb.2 hz.2
      rcases this with e | e <;> simp [e]
    · apply (Set.toFinite ({a} : Set Plane)).subset
      intro z hz
      by_contra hz'
      exact h2 ⟨z, hz, hz'⟩
  · rw [Set.not_nonempty_iff_eq_empty] at h1
    rw [h1]
    exact Set.finite_empty

/-- every point of the annulus is the center of a small disk of an admissible configuration -/
lemma w_repr {N : ℝ} (hN : 0 < N) (w : Plane) (h1 : N ≤ ‖w‖) (h2 : ‖w‖ ≤ 3 * N) :
    ∃ c : Plane, ‖c‖ = 2 * N ∧ ‖w - c‖ = N := by
  have hm : 0 < ‖w‖ := by linarith
  set m := ‖w‖ with hmdef
  have hρ : (0:ℝ) ≤ 2 * N := by linarith
  set a : Plane := (2 * N / m) • w with ha
  have hna : ‖a‖ = 2 * N := by
    rw [ha, w_norm_smul, abs_of_nonneg (by positivity), ← hmdef]
    field_simp
  have hnb : ‖-a‖ = 2 * N := by rw [norm_neg, hna]
  have hfa : ‖w - a‖ ≤ N := by
    have : w - a = (1 - 2 * N / m) • w := by rw [ha, sub_smul, one_smul]
    rw [this, w_norm_smul]
    have : |1 - 2 * N / m| * m = |m - 2 * N| := by
      rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm]
      congr 1
      field_simp
    rw [← hmdef, this, abs_le]
    constructor <;> linarith
  have hfb : N ≤ ‖w - -a‖ := by
    have : w - -a = (1 + 2 * N / m) • w := by rw [ha, add_smul, one_smul]; abel
    rw [this, w_norm_smul, abs_of_pos (by positivity)]
    rw [← hmdef]
    have : (1 + 2 * N / m) * m = m + 2 * N := by field_simp
    rw [this]
    linarith
  obtain ⟨c, hc, hcv⟩ := w_sphere_ivt 0 hρ (fun c => ‖w - c‖) (by fun_prop) a (-a)
    (by simpa using hna) (by simpa using hnb) N hfa hfb
  refine ⟨c, ?_, hcv⟩
  simpa using hc

lemma w_pos_N {n : ℕ} (hn : 0 < n) : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn

/-- the jump argument: no point of S lies strictly between the center and the outer circle -/
lemma w_jump {N : ℝ} (hN : 0 < N) (S : Finset Plane)
    (H2 : ∀ w : Plane, N ≤ ‖w‖ → ‖w‖ ≤ 3 * N → Even (countInDisk S w N))
    (p : Plane) (hp : p ∈ S) (hp0 : 0 < ‖p‖) (hp4 : ‖p‖ < 4 * N) : False := by
  set r := ‖p‖ with hr
  set lo := max N |r - N| with hlo
  set hi := min (3 * N) (r + N) with hhi
  have hlohi : lo < hi := by
    rw [hlo, hhi, max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  set F : Set ℝ := ⋃ y ∈ (S.erase p : Set Plane),
    (fun w : Plane => ‖w‖) '' (Metric.sphere p N ∩ Metric.sphere y N) with hF
  have hFfin : F.Finite := by
    apply Set.Finite.biUnion (S.erase p).finite_toSet
    intro y hy
    have hy' : y ≠ p := (Finset.mem_erase.1 hy).1
    exact (w_inter_fin (Ne.symm hy') N).image _
  obtain ⟨s, hs, hsF⟩ := ((Set.Ioo_infinite hlohi).sdiff hFfin).nonempty
  have hs1 : lo < s := hs.1
  have hs2 : s < hi := hs.2
  have hloN : N ≤ lo := le_max_left _ _
  have hlo2 : |r - N| ≤ lo := le_max_right _ _
  have hhi3 : hi ≤ 3 * N := min_le_left _ _
  have hhi2 : hi ≤ r + N := min_le_right _ _
  -- IVT on the circle around p
  set a : Plane := p - (N / r) • p with ha
  set b : Plane := p + (N / r) • p with hb
  have hamem : a ∈ Metric.sphere p N := by
    rw [mem_sphere_iff_norm, ha, sub_sub_cancel_left, norm_neg, w_norm_smul,
      abs_of_pos (by positivity), ← hr]
    field_simp
  have hbmem : b ∈ Metric.sphere p N := by
    rw [mem_sphere_iff_norm, hb, add_sub_cancel_left, w_norm_smul,
      abs_of_pos (by positivity), ← hr]
    field_simp
  have hfa : ‖a‖ ≤ s := by
    have : a = (1 - N / r) • p := by rw [ha, sub_smul, one_smul]
    rw [this, w_norm_smul, ← hr]
    have : |1 - N / r| * r = |r - N| := by
      rw [← abs_of_pos hp0, ← abs_mul, abs_of_pos hp0]
      congr 1
      field_simp
    rw [this]
    linarith
  have hfb : s ≤ ‖b‖ := by
    have : b = (1 + N / r) • p := by rw [hb, add_smul, one_smul]
    rw [this, w_norm_smul, abs_of_pos (by positivity), ← hr]
    have : (1 + N / r) * r = r + N := by field_simp
    rw [this]
    linarith
  obtain ⟨w₀, hw₀, hw₀s⟩ := w_sphere_ivt p hN.le (fun w => ‖w‖) continuous_norm a b hamem hbmem
    s hfa hfb
  have hgen : ∀ y ∈ S.erase p, dist y w₀ ≠ N := by
    intro y hy hyd
    apply hsF
    rw [hF]
    simp only [Set.mem_iUnion]
    refine ⟨y, Finset.mem_coe.2 hy, w₀, ⟨hw₀, ?_⟩, hw₀s⟩
    rw [Metric.mem_sphere, dist_comm]
    exact hyd
  set e : Plane := w₀ - p with he
  have hne : ‖e‖ = N := by rw [he, ← dist_eq_norm]; exact hw₀
  -- eventually conditions
  have hev1 : ∀ y ∈ S.erase p, ∀ᶠ t in 𝓝 (0:ℝ),
      (dist y (w₀ + t • e) ≤ N ↔ dist y w₀ ≤ N) ∧ (dist y (w₀ - t • e) ≤ N ↔ dist y w₀ ≤ N) := by
    intro y hy
    have tp : Tendsto (fun t : ℝ => dist y (w₀ + t • e)) (𝓝 0) (𝓝 (dist y w₀)) := by
      have hc : Continuous (fun t : ℝ => dist y (w₀ + t • e)) := by fun_prop
      simpa using hc.tendsto 0
    have tm : Tendsto (fun t : ℝ => dist y (w₀ - t • e)) (𝓝 0) (𝓝 (dist y w₀)) := by
      have hc : Continuous (fun t : ℝ => dist y (w₀ - t • e)) := by fun_prop
      simpa using hc.tendsto 0
    rcases lt_or_gt_of_ne (hgen y hy) with hlt | hgt
    · filter_upwards [tp.eventually_lt_const hlt, tm.eventually_lt_const hlt] with t h1 h2
      constructor
      · constructor <;> intro _ <;> linarith
      · constructor <;> intro _ <;> linarith
    · filter_upwards [tp.eventually_const_lt hgt, tm.eventually_const_lt hgt] with t h1 h2
      constructor
      · constructor <;> intro h <;> linarith
      · constructor <;> intro h <;> linarith
  have hev2 : ∀ᶠ t in 𝓝 (0:ℝ), N < ‖w₀ + t • e‖ ∧ ‖w₀ + t • e‖ < 3 * N ∧
      N < ‖w₀ - t • e‖ ∧ ‖w₀ - t • e‖ < 3 * N ∧ t < 1 := by
    have tp : Tendsto (fun t : ℝ => ‖w₀ + t • e‖) (𝓝 0) (𝓝 s) := by
      have hc : Continuous (fun t : ℝ => ‖w₀ + t • e‖) := by fun_prop
      simpa [hw₀s] using hc.tendsto 0
    have tm : Tendsto (fun t : ℝ => ‖w₀ - t • e‖) (𝓝 0) (𝓝 s) := by
      have hc : Continuous (fun t : ℝ => ‖w₀ - t • e‖) := by fun_prop
      simpa [hw₀s] using hc.tendsto 0
    have hNs : N < s := by linarith
    have hs3 : s < 3 * N := by linarith
    filter_upwards [tp.eventually_const_lt hNs, tp.eventually_lt_const hs3,
      tm.eventually_const_lt hNs, tm.eventually_lt_const hs3,
      (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).eventually_lt_const one_pos]
      with t h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hall : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ (N < ‖w₀ + t • e‖ ∧ ‖w₀ + t • e‖ < 3 * N ∧
      N < ‖w₀ - t • e‖ ∧ ‖w₀ - t • e‖ < 3 * N ∧ t < 1) ∧ ∀ y ∈ S.erase p,
      (dist y (w₀ + t • e) ≤ N ↔ dist y w₀ ≤ N) ∧ (dist y (w₀ - t • e) ≤ N ↔ dist y w₀ ≤ N) := by
    have h3 := (Filter.eventually_all_finset (S.erase p)).2 hev1
    filter_upwards [eventually_mem_nhdsWithin, (hev2.and h3).filter_mono nhdsWithin_le_nhds]
      with t h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨t, ht0, ⟨hp1, hp2, hm1, hm2, ht1⟩, hty⟩ := hall.exists
  have ep := H2 (w₀ + t • e) hp1.le hp2.le
  have em := H2 (w₀ - t • e) hm1.le hm2.le
  have hpout : ¬ dist p (w₀ + t • e) ≤ N := by
    have : p - (w₀ + t • e) = (-(1 + t)) • e := by rw [he]; module
    rw [dist_eq_norm, this, w_norm_smul, hne, abs_of_neg (by linarith)]
    nlinarith
  have hpin : dist p (w₀ - t • e) ≤ N := by
    have : p - (w₀ - t • e) = (t - 1) • e := by rw [he]; module
    rw [dist_eq_norm, this, w_norm_smul, hne, abs_of_neg (by linarith)]
    nlinarith
  have key : countInDisk S (w₀ - t • e) N = countInDisk S (w₀ + t • e) N + 1 := by
    unfold countInDisk
    classical
    have hnot : p ∉ S.filter (fun q => q ∈ Metric.closedBall (w₀ + t • e) N) := by
      simp only [Finset.mem_filter, Metric.mem_closedBall, not_and]
      intro _
      exact hpout
    have hset : S.filter (fun q => q ∈ Metric.closedBall (w₀ - t • e) N) =
        insert p (S.filter (fun q => q ∈ Metric.closedBall (w₀ + t • e) N)) := by
      ext q
      simp only [Finset.mem_filter, Metric.mem_closedBall, Finset.mem_insert]
      by_cases hq : q = p
      · simp only [hq, true_or, iff_true]
        exact ⟨hp, hpin⟩
      · simp only [hq, false_or]
        constructor
        · rintro ⟨hqS, hqd⟩
          have := hty q (Finset.mem_erase.2 ⟨hq, hqS⟩)
          exact ⟨hqS, this.1.2 (this.2.1 hqd)⟩
        · rintro ⟨hqS, hqd⟩
          have := hty q (Finset.mem_erase.2 ⟨hq, hqS⟩)
          exact ⟨hqS, this.2.2 (this.1.1 hqd)⟩
    convert congrArg Finset.card hset using 1
    rw [Finset.card_insert_of_notMem hnot]
  rw [key] at em
  exact (Nat.not_even_iff_odd.2 (ep.add_one)) em

lemma w_core {N : ℝ} (hN : 0 < N) (S : Finset Plane)
    (HS : ∀ p ∈ S, ‖p‖ ≤ 4 * N)
    (H1 : ∀ c : Plane, ‖c‖ = 2 * N → Odd (countInDisk S c (2 * N)))
    (H2 : ∀ w : Plane, N ≤ ‖w‖ → ‖w‖ ≤ 3 * N → Even (countInDisk S w N)) : False := by
  have hC : ∀ p ∈ S, p = 0 ∨ ‖p‖ = 4 * N := by
    intro p hp
    by_contra hc
    push Not at hc
    have h0 : 0 < ‖p‖ := norm_pos_iff.2 hc.1
    exact w_jump hN S H2 p hp h0 (lt_of_le_of_ne (HS p hp) hc.2)
  -- a point of norm N
  obtain ⟨w, hw⟩ : ∃ w : Plane, ‖w‖ = N := by
    obtain ⟨w, hw⟩ := (NormedSpace.sphere_nonempty (E := Plane) (x := 0) (r := N)).2 hN.le
    exact ⟨w, by simpa using hw⟩
  have h0 : (0 : Plane) ∉ S := by
    intro h0S
    have := H2 w hw.ge (by linarith)
    unfold countInDisk at this
    classical
    have hset : S.filter (fun q => q ∈ Metric.closedBall w N) = {0} := by
      ext q
      simp only [Finset.mem_filter, Metric.mem_closedBall, Finset.mem_singleton]
      constructor
      · rintro ⟨hqS, hqd⟩
        rcases hC q hqS with h | h
        · exact h
        · exfalso
          have : ‖q‖ ≤ dist q w + ‖w‖ := by
            rw [dist_eq_norm]; exact norm_le_norm_sub_add q w
          linarith
      · rintro rfl
        refine ⟨h0S, ?_⟩
        rw [dist_eq_norm, zero_sub, norm_neg, hw]
    rw [hset] at this
    simp at this
  have h4 : ∀ q ∈ S, ‖q‖ = 4 * N := fun q hq =>
    (hC q hq).resolve_left (fun h => h0 (h ▸ hq))
  set G : Finset ℝ := S.image (fun q => q 0 / 2) with hG
  have hint : (-(2 * N)) < 2 * N := by linarith
  obtain ⟨s, hs, hsG⟩ := ((Set.Icc_infinite hint).sdiff G.finite_toSet).nonempty
  have hρ : (0:ℝ) ≤ 2 * N := by linarith
  have hamem : EuclideanSpace.single (0 : Fin 2) (-(2 * N)) ∈ Metric.sphere (0 : Plane) (2 * N) := by
    simp [abs_of_pos hN]
  have hbmem : EuclideanSpace.single (0 : Fin 2) (2 * N) ∈ Metric.sphere (0 : Plane) (2 * N) := by
    simp [abs_of_pos hN]
  obtain ⟨c, hc, hc0⟩ := w_sphere_ivt 0 hρ (fun c : Plane => c 0) (by fun_prop) _ _ hamem hbmem s
    (by simpa using hs.1) (by simpa using hs.2)
  have hcn : ‖c‖ = 2 * N := by simpa using hc
  have hodd := H1 c hcn
  unfold countInDisk at hodd
  classical
  have hset : S.filter (fun q => q ∈ Metric.closedBall c (2 * N)) = ∅ := by
    ext q
    simp only [Finset.mem_filter, Metric.mem_closedBall, Finset.notMem_empty, iff_false, not_and]
    intro hqS hqd
    have hq4 := h4 q hqS
    have hpl := parallelogram_law_with_norm ℝ (q - c) c
    rw [dist_eq_norm] at hqd
    have e1 : q - c + c = q := by abel
    rw [e1, hq4, hcn] at hpl
    have hz : ‖q - c - c‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg (q - c)]
    have hz' : q - c - c = 0 := by
      have : ‖q - c - c‖ = 0 := by nlinarith [norm_nonneg (q - c - c)]
      exact norm_eq_zero.1 this
    have hq : q = c + c := by rw [sub_sub, sub_eq_zero] at hz'; exact hz'
    apply hsG
    rw [hG, Finset.coe_image]
    refine ⟨q, hqS, ?_⟩
    simp only [hq, PiLp.add_apply, hc0]
    ring
  rw [hset] at hodd
  simp at hodd

lemma w_tp1 {N : ℝ} (c : Plane) (hc : ‖c‖ = 2 * N) : IsTangentPair 0 (2 * N) c (-c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    have := dist_triangle z c 0
    rw [dist_zero_right, dist_zero_right] at this
    rw [dist_zero_right]
    linarith
  · intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    have := dist_triangle z (-c) 0
    rw [dist_zero_right, dist_zero_right, norm_neg] at this
    rw [dist_zero_right]
    linarith
  · rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ c, w_norm_smul, hc]
    norm_num

lemma w_tp2 {N : ℝ} (c w : Plane) (hw : ‖w - c‖ = N) :
    IsTangentPair c N w ((2:ℝ) • c - w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    have := dist_triangle z w c
    rw [dist_eq_norm w c, hw] at this
    linarith
  · intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    have := dist_triangle z ((2:ℝ) • c - w) c
    have e : (2:ℝ) • c - w - c = -(w - c) := by module
    rw [dist_eq_norm ((2:ℝ) • c - w) c, e, norm_neg, hw] at this
    linarith
  · have e : w - ((2:ℝ) • c - w) = (2:ℝ) • (w - c) := by module
    rw [dist_eq_norm, e, w_norm_smul, hw]
    norm_num

end OMA.S_mo_208008

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208008.main) := by
  rintro ⟨n, k, hn, S, -, hS, H⟩
  have hN := OMA.S_mo_208008.w_pos_N hn
  apply OMA.S_mo_208008.w_core hN S
  · intro p hp
    have := hS p hp
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this
  · intro c hc
    exact (H c (-c) (OMA.S_mo_208008.w_tp1 c hc)).1
  · intro w h1 h2
    obtain ⟨c, hc, hwc⟩ := OMA.S_mo_208008.w_repr hN w h1 h2
    exact ((H c (-c) (OMA.S_mo_208008.w_tp1 c hc)).2.2.1 w ((2:ℝ) • c - w)
      (OMA.S_mo_208008.w_tp2 c w hwc)).1
