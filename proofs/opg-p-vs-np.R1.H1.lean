import OMAReductions.R_opg_p_vs_np_R1

open OMA.S_opg_p_vs_np

theorem OMA.solution : OMA.R_opg_p_vs_np_R1.H1 := by
  rintro ⟨d, R, L, hR, hlen, hL, hnot⟩ hPNP
  have hNP : L ∈ NPClass := by
    refine ⟨Polynomial.X ^ d + Polynomial.C d, R, hR, fun x => ?_⟩
    have hev : (Polynomial.X ^ d + Polynomial.C d : Polynomial ℕ).eval x.length =
        x.length ^ d + d := by simp
    rw [hev]
    constructor
    · intro hx
      obtain ⟨w, hw, hRw⟩ := (hL x).mp hx
      exact ⟨w, hw.le, hRw⟩
    · rintro ⟨w, -, hRw⟩
      exact (hL x).mpr ⟨w, hlen x w hRw, hRw⟩
  rw [← hPNP] at hNP
  exact hnot hNP
