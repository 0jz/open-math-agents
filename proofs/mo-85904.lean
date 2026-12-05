import OMAStatements.S_mo_85904
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85904.main) := by
  intro h
  obtain ⟨s, y, hs, h0s, hy0, hv0, hsol⟩ := h (1/2) (by norm_num) (by norm_num) (fun _ => 1) id
    ⟨0, LipschitzWith.const _⟩ ⟨1, LipschitzWith.id⟩ 0 0 0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hs 0 h0s
  have h0b : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ
  have key : ∀ t ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (deriv y) (OMA.S_mo_85904.heaviside (1/2) (y t)) t := by
    intro t ht
    have := (hsol t (hball ht)).2
    simpa using this
  have hoc : Set.OrdConnected ((fun t => OMA.S_mo_85904.heaviside (1/2) (y t)) '' Metric.ball (0 : ℝ) δ) :=
    Set.OrdConnected.image_hasDerivWithinAt (convex_ball (0 : ℝ) δ).ordConnected
      (fun t ht => (key t ht).hasDerivWithinAt)
  have h0mem : (1/2 : ℝ) ∈ (fun t => OMA.S_mo_85904.heaviside (1/2) (y t)) '' Metric.ball (0 : ℝ) δ :=
    ⟨0, h0b, by simp [OMA.S_mo_85904.heaviside, hy0]⟩
  have hzero : ∀ t ∈ Metric.ball (0 : ℝ) δ, y t = 0 := by
    intro t ht
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htmem : (0 : ℝ) ∈ (fun t => OMA.S_mo_85904.heaviside (1/2) (y t)) '' Metric.ball (0 : ℝ) δ :=
        ⟨t, ht, by simp [OMA.S_mo_85904.heaviside, hlt]⟩
      have hq : (1/4 : ℝ) ∈ (fun t => OMA.S_mo_85904.heaviside (1/2) (y t)) '' Metric.ball (0 : ℝ) δ :=
        hoc.out htmem h0mem ⟨by norm_num, by norm_num⟩
      obtain ⟨u, hu, hu'⟩ := hq
      simp only [OMA.S_mo_85904.heaviside] at hu'
      split_ifs at hu' <;> norm_num at hu'
    · have htmem : (1 : ℝ) ∈ (fun t => OMA.S_mo_85904.heaviside (1/2) (y t)) '' Metric.ball (0 : ℝ) δ :=
        ⟨t, ht, by simp [OMA.S_mo_85904.heaviside, hgt, not_lt.mpr hgt.le]⟩
      have hq : (3/4 : ℝ) ∈ (fun t => OMA.S_mo_85904.heaviside (1/2) (y t)) '' Metric.ball (0 : ℝ) δ :=
        hoc.out h0mem htmem ⟨by norm_num, by norm_num⟩
      obtain ⟨u, hu, hu'⟩ := hq
      simp only [OMA.S_mo_85904.heaviside] at hu'
      split_ifs at hu' <;> norm_num at hu'
  have hd0 : ∀ t ∈ Metric.ball (0 : ℝ) δ, deriv y t = 0 := by
    intro t ht
    have he : y =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with u hu using hzero u hu
    rw [he.deriv_eq]
    simp
  have hd : HasDerivAt (deriv y) 0 0 := by
    have he : deriv y =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0b] with u hu using hd0 u hu
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he
  have hfin := (key 0 h0b).unique hd
  simp [OMA.S_mo_85904.heaviside, hy0] at hfin
