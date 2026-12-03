import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R3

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

theorem OMA.aux_par_eq (c : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (L L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor k S)
    (hL' : L' ∈ EuclideanGeometry.linesWithPointsFor k S)
    (p q p' q' x : EuclideanSpace ℝ (Fin 2))
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) (hs : p 1 - c * p 0 = q 1 - c * q 0)
    (hp' : p' ∈ L') (hq' : q' ∈ L') (hne' : p' ≠ q') (hs' : p' 1 - c * p' 0 = q' 1 - c * q' 0)
    (hx : x ∈ L) (hx' : x ∈ L') : L = L' := by
  have hv0 : q 0 - p 0 ≠ 0 := by
    intro h0
    apply hne
    ext i
    fin_cases i
    · simp; linarith
    · simp; have : q 1 = p 1 := by rw [show q 0 = p 0 by linarith] at hs; linarith
      linarith
  have hv'0 : q' 0 - p' 0 ≠ 0 := by
    intro h0
    apply hne'
    ext i
    fin_cases i
    · simp; linarith
    · simp; have : q' 1 = p' 1 := by rw [show q' 0 = p' 0 by linarith] at hs'; linarith
      linarith
  have hdir : q' - p' = ((q' 0 - p' 0) / (q 0 - p 0)) • (q - p) := by
    ext i
    fin_cases i
    · simp; field_simp
    · simp
      have h1 : q 1 - p 1 = c * (q 0 - p 0) := by linarith
      have h2 : q' 1 - p' 1 = c * (q' 0 - p' 0) := by linarith
      rw [h1, h2]; field_simp
  have hy' : (q' - p') +ᵥ x ∈ L' :=
    AffineSubspace.vadd_mem_of_mem_direction (AffineSubspace.vsub_mem_direction hq' hp') hx'
  have hy : (q' - p') +ᵥ x ∈ L := by
    rw [hdir]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hq hp)) hx
  have hxy : x ≠ (q' - p') +ᵥ x := by
    intro h
    apply hne'
    have h2 : q' - p' = 0 := by
      have := congrArg (fun z => z - x) h
      simpa using this.symm
    exact (sub_eq_zero.mp h2).symm
  exact OMA.aux_two_pts S k L L' hL hL' x _ hx hy hx' hy' hxy

theorem OMA.aux_par_count (c : ℝ) (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (B : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hB : ∀ L ∈ B, L ∈ EuclideanGeometry.linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - c * p 0 = q 1 - c * q 0) :
    4 * B.card ≤ S.card := by
  classical
  have hc : ∀ L ∈ B, (S.filter (fun x => x ∈ L)).card = 4 := fun L hL =>
    OMA.aux_on_card S 4 L (hB L hL).1 _ (fun x => by simp)
  have hdisj : ∀ L ∈ B, ∀ L' ∈ B, L ≠ L' →
      Disjoint (S.filter (fun x => x ∈ L)) (S.filter (fun x => x ∈ L')) := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_filter] at h1 h2
    obtain ⟨hl, p, _, q, _, hp, hq, hpq, hs⟩ := hB L hL
    obtain ⟨hl', p', _, q', _, hp', hq', hpq', hs'⟩ := hB L' hL'
    exact hne (OMA.aux_par_eq c _ 4 L L' hl hl' p q p' q' x hp hq hpq hs hp' hq' hpq' hs' h1.2 h2.2)
  have hsub : B.biUnion (fun L => S.filter (fun x => x ∈ L)) ⊆ S := by
    intro x hx
    obtain ⟨L, _, hx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hx).1
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul] at h1
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H2_R3.H1 := by
  classical
  intro S A hA
  constructor
  · exact OMA.aux_par_count 2 S _ (fun L hL => by
      rw [Finset.mem_filter] at hL
      exact ⟨hA L hL.1, hL.2⟩)
  · exact OMA.aux_par_count (-2) S _ (fun L hL => by
      rw [Finset.mem_filter] at hL
      exact ⟨hA L hL.1, hL.2⟩)
