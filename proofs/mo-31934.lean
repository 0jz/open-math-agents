import OMAStatements.S_mo_31934
import Mathlib

namespace OMA.W277

open Set Metric in
theorem stay (v : ℂ → ℂ) (p : ℂ) (hv : DifferentiableAt ℝ v p) (hvp : v p = 0)
    (T : ℝ) (γ : ℝ → ℂ) (h0 : γ 0 = p) (hcont : ContinuousOn γ (Icc 0 T))
    (hder : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ 0 (Ici t) t ∨
      HasDerivWithinAt γ (v (γ t)) (Ici t) t) :
    Icc 0 T ⊆ {t | γ t = p} := by
  classical
  obtain ⟨c, hc⟩ := (hv.hasFDerivAt.isBigO_sub).bound
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hc
  apply IsClosed.Icc_subset_of_forall_exists_gt
  · have := hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := p))
    rw [Set.inter_comm]
    exact this
  · exact h0
  · rintro x ⟨hxp, hx⟩ y hy
    have hxp : γ x = p := hxp
    have hxI : x ∈ Icc 0 T := ⟨hx.1, hx.2.le⟩
    obtain ⟨d, hd, hdc⟩ := Metric.continuousWithinAt_iff.mp (hcont x hxI) ε hε
    set b : ℝ := min (x + d / 2) (min y T) with hb
    have hy' : x < y := hy
    have hxb : x < b := by
      rw [hb]; apply lt_min; linarith; exact lt_min hy' hx.2
    have hbT : b ≤ T := (min_le_right _ _).trans (min_le_right _ _)
    have hby : b ≤ y := (min_le_right _ _).trans (min_le_left _ _)
    have hbd : b ≤ x + d / 2 := min_le_left _ _
    have hnear : ∀ t ∈ Icc x b, ‖v (γ t)‖ ≤ c * ‖γ t - p‖ := by
      intro t ht
      have htI : t ∈ Icc 0 T := ⟨hx.1.trans ht.1, ht.2.trans hbT⟩
      have hdist : dist t x < d := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
        linarith [ht.2]
      have h1 := hdc htI hdist
      rw [hxp] at h1
      have h2 := hball h1
      rw [hvp, sub_zero] at h2
      exact h2
    set f' : ℝ → ℂ := fun t => if HasDerivWithinAt γ 0 (Ici t) t then 0 else v (γ t) with hf'
    have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => γ t - p)
      (f' := f') (δ := 0) (K := c) (ε := 0) (a := x) (b := b)
      ((hcont.mono (Icc_subset_Icc hx.1 hbT)).sub continuousOn_const)
      (by
        intro t ht
        have htI : t ∈ Ico 0 T := ⟨hx.1.trans ht.1, lt_of_lt_of_le ht.2 hbT⟩
        simp only [hf']
        split_ifs with hc0
        · exact hc0.sub_const p
        · exact ((hder t htI).resolve_left hc0).sub_const p)
      (by simp [hxp])
      (by
        intro t ht
        have h3 := hnear t ⟨ht.1, ht.2.le⟩
        simp only [hf', add_zero]
        split_ifs with hc0
        · rw [norm_zero]; exact (norm_nonneg _).trans h3
        · exact h3)
      b ⟨hxb.le, le_refl b⟩
    rw [gronwallBound_ε0_δ0] at key
    have hbp : γ b = p := by
      have : ‖γ b - p‖ = 0 := le_antisymm key (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    exact ⟨b, hbp, hxb, hby⟩

open Set Metric in
theorem aux : ∀ (A : ℝ) (S : Set ℂ),
    (∃ v : ℂ → ℂ, OMA.S_mo_31934.Admissible A S v) ↔ 0 ≤ A ∧ S.Subsingleton := by
  intro A S
  constructor
  · rintro ⟨v, -, -, hd, hv0, hbound, hJ⟩
    refine ⟨(norm_nonneg _).trans (hbound 0), ?_⟩
    intro p hp q hq
    by_contra hne
    obtain ⟨T, γ, hT, h0, hTq, hcont, hder, -⟩ := hJ p hp q hq hne
    have := stay v p (hd p) (hv0 p hp) T γ h0 hcont hder ⟨hT.le, le_refl T⟩
    have h2 : γ T = p := this
    exact hne (h2.symm.trans hTq)
  · rintro ⟨hA, hS⟩
    refine ⟨fun _ => 0, hS.countable, hS.pairwise _, differentiable_const 0, fun _ _ => rfl, ?_, ?_⟩
    · intro z
      simpa using hA
    · intro p hp q hq hne
      exact absurd (hS hp hq) hne

end OMA.W277

theorem OMA.solution : type_of% @OMA.S_mo_31934.main := OMA.W277.aux
