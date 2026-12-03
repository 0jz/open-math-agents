import OMAStatements.S_arxiv_2501_11654

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_11654.main := by
  intro Hcurl Hdiv Hvol _ _ _ _ _ _ curl div hcomplex hexact B E dB B₀ hB₀ hdiv₀ hderiv hweak
  have hadv : ∀ t ∈ Ici (0 : ℝ), dB t + curl (E t) = 0 := by
    intro t ht
    have h0 := hweak t ht (dB t + curl (E t))
    rw [← inner_add_left] at h0
    exact inner_self_eq_zero.mp h0
  have hdiv_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s => div (B s)) 0 (Ici (0 : ℝ)) t := by
    intro t ht
    have hcomp : HasDerivWithinAt (fun s => div (B s)) (div (dB t)) (Ici (0 : ℝ)) t :=
      div.hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)
    have hzero : div (dB t) = 0 := by
      have hdB : dB t = -(curl (E t)) := eq_neg_of_add_eq_zero_left (hadv t ht)
      rw [hdB, map_neg, hcomplex (E t), neg_zero]
    rwa [hzero] at hcomp
  have hdiv_const : ∀ t ∈ Ici (0 : ℝ), div (B t) = div (B 0) := by
    have hdiff : DifferentiableOn ℝ (fun s => div (B s)) (Ici (0 : ℝ)) :=
      fun s hs => (hdiv_deriv s hs).differentiableWithinAt
    have hfderiv0 : ∀ s ∈ Ici (0 : ℝ), fderivWithin ℝ (fun u => div (B u)) (Ici (0 : ℝ)) s = 0 := by
      intro s hs
      rw [(hdiv_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici (0 : ℝ) s hs)]
      ext
      simp
    intro t ht
    exact (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero hdiff hfderiv0 ht
      (Set.mem_Ici.mpr le_rfl)
  intro t ht
  have hdiv_eq : div (B t) = div B₀ := by
    rw [hdiv_const t ht, hB₀]
  have hdiv_zero : div (B t) = 0 := hdiv_eq.trans hdiv₀
  exact ⟨hadv t ht, hdiv_eq, hdiv_zero, hexact (B t) hdiv_zero⟩
