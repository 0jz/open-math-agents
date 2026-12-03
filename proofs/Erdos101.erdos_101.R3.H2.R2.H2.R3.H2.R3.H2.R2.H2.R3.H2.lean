import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2_H2_R3

theorem OMA.aux_col_line (p0 q0 : EuclideanSpace ℝ (Fin 2)) :
    Collinear ℝ ((affineSpan ℝ {p0, q0} : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_iff_of_mem (p₀ := p0) (left_mem_affineSpan_pair ℝ p0 q0)]
  refine ⟨q0 -ᵥ p0, fun p hp => ?_⟩
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  exact ⟨r, by simp [AffineMap.lineMap_apply]⟩

theorem OMA.aux_line_unique (S : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor k S) (p q : EuclideanSpace ℝ (Fin 2))
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : L = affineSpan ℝ {p, q} := by
  obtain ⟨⟨p0, _, q0, _, _, rfl⟩, _⟩ := hL
  have := (OMA.aux_col_line p0 q0).affineSpan_eq_of_ne hp hq hne
  rw [AffineSubspace.affineSpan_coe] at this
  exact this.symm

theorem OMA.aux_two_pts (S : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor k S)
    (hL' : L' ∈ EuclideanGeometry.linesWithPointsFor k S) (p q : EuclideanSpace ℝ (Fin 2))
    (hp : p ∈ L) (hq : q ∈ L) (hp' : p ∈ L') (hq' : q ∈ L') (hne : p ≠ q) : L = L' := by
  rw [OMA.aux_line_unique S k L hL p q hp hq hne, OMA.aux_line_unique S k L' hL' p q hp' hq' hne]

theorem OMA.aux_on_card (S : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor k (S : Set (EuclideanSpace ℝ (Fin 2))))
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (hP : ∀ x, x ∈ P ↔ x ∈ S ∧ x ∈ L) : P.card = k := by
  have h := hL.2
  have e : ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2)))) = (P : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, hP]
    tauto
  rw [e, Set.ncard_coe_finset] at h
  exact h

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2_H2_R3.H2 := by
  classical
  intro S A hA
  have hc : ∀ L ∈ A, (S.filter (fun x => x ∈ L)).card = 4 := fun L hL =>
    OMA.aux_on_card S 4 L (hA L hL) _ (fun x => by simp)
  have hdisj : ∀ L ∈ A, ∀ L' ∈ A, L ≠ L' →
      Disjoint (S.filter (fun x => x ∈ L)).offDiag (S.filter (fun x => x ∈ L')).offDiag := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    rw [Finset.mem_offDiag] at h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (OMA.aux_two_pts _ 4 L L' (hA L hL) (hA L' hL') p q h1.1.2 h1.2.1.2 h2.1.2 h2.2.1.2 h1.2.2)
  have hsub : A.biUnion (fun L => (S.filter (fun x => x ∈ L)).offDiag) ⊆ S.offDiag := by
    intro x hx
    obtain ⟨L, _, hx⟩ := Finset.mem_biUnion.mp hx
    rw [Finset.mem_offDiag] at hx ⊢
    simp only [Finset.mem_filter] at hx
    exact ⟨hx.1.1, hx.2.1.1, hx.2.2⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.offDiag_card] at h1
  have h2 : ∑ L ∈ A, (S.filter (fun x => x ∈ L)).offDiag.card = 12 * A.card := by
    rw [Finset.sum_congr rfl (fun L hL => by rw [Finset.offDiag_card, hc L hL]), Finset.sum_const,
      smul_eq_mul, mul_comm]
  rw [h2, ← Nat.mul_sub_one] at h1
  exact h1
