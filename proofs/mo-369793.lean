import OMAStatements.S_mo_369793

theorem OMA.solution : type_of% @OMA.S_mo_369793.main := by
  intro X Y f g s
  unfold OMA.S_mo_369793.step
  constructor
  · intro h
    have hPrevious : s.1 = s.2 := congrArg Prod.snd h
    have hCurrent : (f s.1.1 s.1.2, g s.2.1 s.2.2) = s.1 := congrArg Prod.fst h
    refine ⟨hPrevious.symm, congrArg Prod.fst hCurrent, ?_⟩
    have hg : g s.2.1 s.2.2 = s.1.2 := congrArg Prod.snd hCurrent
    simpa only [hPrevious.symm] using hg
  · rintro ⟨hPrevious, hf, hg⟩
    apply Prod.ext
    · apply Prod.ext
      · exact hf
      · change g s.2.1 s.2.2 = s.1.2
        rw [hPrevious]
        exact hg
    · exact hPrevious.symm
