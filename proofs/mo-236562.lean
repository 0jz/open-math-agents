import OMAStatements.S_mo_236562

theorem OMA.solution : type_of% @OMA.S_mo_236562.main := by
  intro X F C hzero hadd hfixed p
  constructor
  · rintro ⟨c, hc, t, ht⟩
    have hp : p = c := calc
      p = F 0 p := (hzero p).symm
      _ = F (-t + t) p := by rw [neg_add_cancel]
      _ = F (-t) (F t p) := hadd (-t) t p
      _ = F (-t) c := congrArg (F (-t)) ht
      _ = c := hfixed c hc (-t)
    rw [hp]
    exact hc
  · intro hp
    exact ⟨p, hp, 0, hzero p⟩
