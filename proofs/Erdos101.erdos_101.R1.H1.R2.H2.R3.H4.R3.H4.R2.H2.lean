import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3_H4_R2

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

theorem OMA.aux_deg3 (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hA : ∀ L ∈ A, L ∈ EuclideanGeometry.linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ S) (B : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hB : ∀ L, L ∈ B ↔ L ∈ A ∧ p ∈ L) : 3 * B.card + 1 ≤ S.card := by
  classical
  have hc : ∀ L ∈ B, ((S.filter (fun x => x ∈ L)).erase p).card = 3 := by
    intro L hL
    have h4 := OMA.aux_on_card S 4 L (hA L ((hB L).mp hL).1) (S.filter (fun x => x ∈ L)) (fun x => by simp)
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, ((hB L).mp hL).2⟩), h4]
  have hdisj : ∀ L ∈ B, ∀ L' ∈ B, L ≠ L' →
      Disjoint ((S.filter (fun x => x ∈ L)).erase p) ((S.filter (fun x => x ∈ L')).erase p) := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro q h1 h2
    rw [Finset.mem_erase, Finset.mem_filter] at h1 h2
    exact hne (OMA.aux_two_pts _ 4 L L' (hA L ((hB L).mp hL).1) (hA L' ((hB L').mp hL').1) p q
      ((hB L).mp hL).2 h1.2.2 ((hB L').mp hL').2 h2.2.2 (Ne.symm h1.1))
  have hsub : B.biUnion (fun L => (S.filter (fun x => x ∈ L)).erase p) ⊆ S.erase p := by
    intro x hx
    obtain ⟨L, _, hx⟩ := Finset.mem_biUnion.mp hx
    rw [Finset.mem_erase, Finset.mem_filter] at hx
    exact Finset.mem_erase.mpr ⟨hx.1, hx.2.1⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem hp] at h1
  have : 0 < S.card := Finset.card_pos.mpr ⟨p, hp⟩
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3_H4_R2.H2 := by
  classical
  intro S A hA
  constructor
  · have hc : ∀ L ∈ A, (S.filter (fun x => x ∈ L)).card = 4 := fun L hL =>
      OMA.aux_on_card S 4 L (hA L hL) _ (fun x => by simp)
    have e1 : ∀ p ∈ S, (A.filter (fun L => p ∈ L)).card = ∑ L ∈ A, if p ∈ L then 1 else 0 :=
      fun p _ => Finset.card_filter _ _
    have e2 : ∀ L ∈ A, (∑ p ∈ S, if p ∈ L then 1 else 0) = 4 := fun L hL => by
      rw [← Finset.card_filter]; exact hc L hL
    rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.sum_congr rfl e2, Finset.sum_const,
      smul_eq_mul, mul_comm]
  · intro p hp
    have := OMA.aux_deg3 S A hA p hp (A.filter (fun L => p ∈ L)) (fun L => by simp)
    omega
