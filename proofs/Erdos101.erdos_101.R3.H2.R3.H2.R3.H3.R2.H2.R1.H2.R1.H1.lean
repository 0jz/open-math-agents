import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R1_H2_R1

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

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R1_H2_R1.H1 := by
  classical
  intro T _ x _ y _ _ hL
  exact OMA.aux_on_card T 4 _ hL _ (fun z => by simp)
