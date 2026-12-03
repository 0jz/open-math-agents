import OMAStatements.S_mo_230748

theorem OMA.solution : type_of% @OMA.S_mo_230748.main := by
  intro a b c d e f h
  have h00 := h 0 0
  have h10 := h 1 0
  have hn10 := h (-1) 0
  have h01 := h 0 1
  have h0n1 := h 0 (-1)
  have h11 := h 1 1
  norm_num at h00 h10 hn10 h01 h0n1 h11
  have hb : b = 0 := by linarith only [h10, hn10]
  have hc : c = 0 := by linarith only [h01, h0n1]
  have hd_relation : d = 2 * f := by linarith only [h00, h10, hb]
  have hf_relation : f = 2 * d := by linarith only [h00, h01, hc]
  have hd : d = 0 := by linarith only [hd_relation, hf_relation]
  have hf : f = 0 := by linarith only [hf_relation, hd]
  have he : e = 0 := by linarith only [h00, hb, hc, hd, hf, h11]
  exact ⟨h00, hb, hc, hd, he, hf⟩
