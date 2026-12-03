import OMAStatements.S_mo_236562
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_236562.main := by
  intro X F C h0 hcomp hfix p
  constructor
  · rintro ⟨c, hc, t, htp⟩
    have hinv : F (-t) (F t p) = p := by
      rw [← hcomp]
      simpa [h0] using (h0 p)
    have hpc : p = c := by
      calc
        p = F (-t) (F t p) := hinv.symm
        _ = F (-t) c := by rw [htp]
        _ = c := hfix c hc (-t)
    simpa [hpc] using hc
  · intro hp
    refine ⟨p, hp, 0, ?_⟩
    exact h0 p
