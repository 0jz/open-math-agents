import OMAStatements.S_mo_232650
import Mathlib

open Set Topology OMA.S_mo_232650

private lemma denseS : Dense S := by
  have h : Dense ({0}ᶜ : Set ℂ) := dense_compl_singleton 0
  exact (h.prod dense_univ).mono (fun p hp => Or.inl hp.1)

private lemma notopenS : ¬ IsOpen S := by
  intro h
  have ho := h.preimage (continuous_const.prodMk continuous_id : Continuous (fun z : ℂ => ((0 : ℂ), z)))
  have he : (fun z : ℂ => ((0 : ℂ), z)) ⁻¹' S = {0} := by ext; simp [S]
  rw [he] at ho
  exact (not_isOpen_singleton 0) ho

private lemma notlcS : ¬ IsLocallyClosed S := by
  rintro ⟨u, c, hu, hc, he⟩
  have hs : S ⊆ c := he ▸ inter_subset_right
  have hh := closure_minimal hs hc
  rw [denseS.closure_eq] at hh
  rw [eq_univ_of_univ_subset hh, inter_univ] at he
  exact notopenS (he ▸ hu)

theorem OMA.solution : type_of% @OMA.S_mo_232650.main := by
  refine ⟨notlcS, fun h => ?_⟩
  apply notopenS
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨k, hk, hn⟩ := exists_compact_mem_nhds (⟨x,hx⟩ : S)
  rw [nhds_subtype, Filter.mem_comap] at hn
  obtain ⟨t, ht, htk⟩ := hn
  obtain ⟨u, hut, hu, hxu⟩ := mem_nhds_iff.mp ht
  have hi : u ∩ S ⊆ Subtype.val '' k := by
    intro y hy
    exact ⟨⟨y,hy.2⟩, htk (show ((⟨y,hy.2⟩ : S) : ℂ × ℂ) ∈ t from hut hy.1), rfl⟩
  have hc := closure_minimal hi (hk.image continuous_subtype_val).isClosed
  have hd := hu.inter_closure (t := S)
  rw [denseS.closure_eq, inter_univ] at hd
  refine mem_nhds_iff.mpr ⟨u, ?_, hu, hxu⟩
  intro y hy
  obtain ⟨z, _, rfl⟩ := hc (hd hy)
  exact z.property
