import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H1 := by
  intro h g hg
  have hn : 1 ≤ g.n := by
    by_contra hlt
    have h0 : g.n = 0 := by omega
    obtain ⟨⟨X, -, Y, -, hXY⟩, -⟩ := hg
    apply hXY
    ext i j
    have hi : ∀ a : Fin (g.n + 1), a = ⟨0, by omega⟩ := fun a => Fin.ext (by omega)
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun b _ hb => absurd (hi b) hb) (by simp),
      Finset.sum_eq_single ⟨0, by omega⟩ (fun b _ hb => absurd (hi b) hb) (by simp)]
    rw [hi i, hi j]
    ring
  obtain ⟨C, hC, order, hord, T, hT, hcurv, hstress, k, m, h1, h2⟩ := h g hn hg
  exact ⟨C, hC, order, hord, T, hT, hcurv, hstress, 1 / ((k : ℝ) + 1), (m : ℝ) + 1,
    by positivity, by positivity, h1, h2⟩
