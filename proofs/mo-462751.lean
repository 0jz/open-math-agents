import OMAStatements.S_mo_462751

open Finset
open OMA.S_mo_462751

lemma OMA.nbrgImpossible : ¬ NBRG 24 12 7 := by
  classical
  rintro ⟨G, hreg, hcommon⟩
  let C (x : Fin 24) := insert x (G.neighborFinset x)
  have hmem (x y : Fin 24) : y ∈ C x ↔ y = x ∨ G.Adj x y := by
    simp [C]
  have hcard (x : Fin 24) : (C x).card = 13 := by
    have hx : x ∉ G.neighborFinset x := by simp
    change (insert x (G.neighborFinset x)).card = 13
    rw [Finset.card_insert_of_notMem hx, G.card_neighborFinset_eq_degree, hreg.degree_eq]
  have hover (x y : Fin 24) (hxy : G.Adj x y) : 9 ≤ (C x ∩ C y).card := by
    let S := (G.commonNeighbors x y).toFinset
    have hs : 7 ≤ S.card := by
      simpa [S, Nat.card_eq_fintype_card] using hcommon x y hxy
    have hx : x ∉ S := by
      simp [S, G.mem_commonNeighbors]
    have hy : y ∉ insert x S := by
      simp [S, G.mem_commonNeighbors, hxy.ne.symm]
    have hsub : insert y (insert x S) ⊆ C x ∩ C y := by
      intro z hz
      simp only [Finset.mem_insert] at hz
      simp only [Finset.mem_inter, hmem]
      rcases hz with rfl | rfl | hz
      · exact ⟨Or.inr hxy, Or.inl rfl⟩
      · exact ⟨Or.inl rfl, Or.inr hxy.symm⟩
      · have hz' : G.Adj x z ∧ G.Adj y z := by simpa [S, G.mem_commonNeighbors] using hz
        exact ⟨Or.inr hz'.1, Or.inr hz'.2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hy, Finset.card_insert_of_notMem hx] at hc
    omega
  have hout (x y : Fin 24) (hy : y ∉ C x) : 5 ≤ (C x ∩ C y).card := by
    have hu : (C x ∪ C y).card ≤ 24 := by simpa using Finset.card_le_univ (C x ∪ C y)
    have hi := Finset.card_union_add_card_inter (C x) (C y)
    rw [hcard, hcard] at hi
    have hpos : 0 < (C x ∩ C y).card := by omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    obtain ⟨hxz, hyz⟩ := Finset.mem_inter.mp hz
    have hxy : ¬ G.Adj x y := fun h => hy ((hmem x y).2 (Or.inr h))
    have hne : y ≠ x := fun h => hy ((hmem x y).2 (Or.inl h))
    have ax : G.Adj x z := ((hmem x z).1 hxz).resolve_left (by
      intro h
      subst z
      exact ((hmem y x).1 hyz).elim (fun h => hne h.symm) (fun h => hxy h.symm))
    have ay : G.Adj y z := ((hmem y z).1 hyz).resolve_left (fun h => hy (h ▸ hxz))
    have h1 := hover x z ax
    have h2 := hover y z ay
    have h3 := Finset.card_union_add_card_inter (C x ∩ C z) (C y ∩ C z)
    have h4 : ((C x ∩ C z) ∪ (C y ∩ C z)).card ≤ 13 := by
      rw [← hcard z]
      apply Finset.card_le_card
      intro w hw
      exact (Finset.mem_union.mp hw).elim (fun h => (Finset.mem_inter.mp h).2)
        (fun h => (Finset.mem_inter.mp h).2)
    have h5 : ((C x ∩ C z) ∩ (C y ∩ C z)).card ≤ (C x ∩ C y).card := by
      apply Finset.card_le_card
      intro w hw
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hw
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp hb).1⟩
    omega
  let x : Fin 24 := 0
  let A := G.neighborFinset x
  let B := (C x)ᶜ
  have hA : A.card = 12 := by
    change (G.neighborFinset x).card = 12
    rw [G.card_neighborFinset_eq_degree, hreg.degree_eq]
  have hB : B.card = 11 := by
    simp [B, Finset.card_compl, hcard]
  have hlow (y : Fin 24) (hy : y ∈ B) : 5 ≤ (Finset.bipartiteAbove G.Adj A y).card := by
    have hy' : y ∉ C x := Finset.mem_compl.mp hy
    refine (hout x y hy').trans (Finset.card_le_card ?_)
    intro z hz
    obtain ⟨hzx, hzy⟩ := Finset.mem_inter.mp hz
    have hzN : G.Adj x z := ((hmem x z).1 hzx).resolve_left (by
      intro h
      subst z
      rcases (hmem y x).1 hzy with he | ha
      · exact hy' ((hmem x y).2 (Or.inl he.symm))
      · exact hy' ((hmem x y).2 (Or.inr ha.symm)))
    have hzY : G.Adj y z := ((hmem y z).1 hzy).resolve_left (fun h => hy' (h ▸ hzx))
    exact Finset.mem_filter.mpr ⟨by simpa [A] using hzN, hzY⟩
  have hupp (y : Fin 24) (hy : y ∈ A) : (Finset.bipartiteBelow G.Adj B y).card ≤ 4 := by
    have hxy : G.Adj x y := by simpa [A] using hy
    have hI := hover y x hxy.symm
    have hD := Finset.card_sdiff_add_card_inter (C y) (C x)
    rw [hcard] at hD
    refine (Finset.card_le_card (t := C y \ C x) ?_).trans (by omega)
    intro z hz
    obtain ⟨hzB, hzy⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_sdiff.mpr ⟨(hmem y z).2 (Or.inr hzy.symm), Finset.mem_compl.mp hzB⟩
  have h := Finset.card_mul_le_card_mul G.Adj hlow hupp
  rw [hB, hA] at h
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462751.main) := by
  intro h
  exact OMA.nbrgImpossible h.2
