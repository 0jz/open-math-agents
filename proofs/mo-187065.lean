import OMAStatements.S_mo_187065
import Mathlib

theorem OMA.rect_aux (N : ℕ) :
    Set.Icc (0 : ℝ) ((N : ℝ) + 1) ×ˢ Set.Icc (0 : ℝ) 1 =
      convexHull ℝ (OMA.S_mo_187065.lattice ''
        ((({0, (N : ℤ) + 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ) : Finset (ℤ × ℤ)) :
          Set (ℤ × ℤ))) := by
  have h1 : OMA.S_mo_187065.lattice ''
      ((({0, (N : ℤ) + 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) =
      ({0, (N : ℝ) + 1} : Set ℝ) ×ˢ ({0, 1} : Set ℝ) := by
    rw [Finset.coe_product]
    have h2 : OMA.S_mo_187065.lattice =
        fun p : ℤ × ℤ => (((p.1 : ℤ) : ℝ), ((p.2 : ℤ) : ℝ)) := rfl
    rw [h2, ← Set.prod_image_image_eq]
    simp [Set.image_insert_eq]
  rw [h1, convexHull_prod, convexHull_pair, convexHull_pair, segment_eq_Icc (by positivity),
    segment_eq_Icc zero_le_one]

theorem OMA.solution : type_of% @OMA.S_mo_187065.main := by
  constructor
  · intro P _
    have ha : (0 : ℤ) ≤ (OMA.S_mo_187065.i P : ℤ) := Int.natCast_nonneg _
    have hb : (0 : ℤ) ≤ (OMA.S_mo_187065.v P : ℤ) := Int.natCast_nonneg _
    have hab := mul_nonneg ha hb
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
    · unfold OMA.S_mo_187065.invariant at h
      have h0 : (OMA.S_mo_187065.i P : ℤ) = 0 := by
        nlinarith [sq_nonneg (OMA.S_mo_187065.i P : ℤ)]
      exact_mod_cast h0
    · simp [OMA.S_mo_187065.invariant, h]
    · unfold OMA.S_mo_187065.invariant
      nlinarith
  · intro N
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    set P : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) ((N : ℝ) + 1) ×ˢ Set.Icc (0 : ℝ) 1 with hP
    have hint : interior P = Set.Ioo (0 : ℝ) ((N : ℝ) + 1) ×ˢ Set.Ioo (0 : ℝ) 1 := by
      rw [hP, interior_prod_eq, interior_Icc, interior_Icc]
    have hfr : frontier P = P \ interior P := (isClosed_Icc.prod isClosed_Icc).frontier_eq
    have hi : OMA.S_mo_187065.i P = 0 := by
      have hempty : OMA.S_mo_187065.lattice ⁻¹' interior P = ∅ := by
        rw [hint]
        ext ⟨a, b⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo, Set.mem_empty_iff_false,
          iff_false, OMA.S_mo_187065.lattice]
        rintro ⟨-, h1, h2⟩
        have h1' : (0 : ℤ) < b := by exact_mod_cast h1
        have h2' : b < 1 := by exact_mod_cast h2
        omega
      simp [OMA.S_mo_187065.i, hempty]
    refine ⟨P, ⟨?_, _, OMA.rect_aux N⟩, ?_, ?_, ?_⟩
    · rw [hint]
      refine ⟨((1 : ℝ) / 2, (1 : ℝ) / 2), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num <;> linarith
    · simp [OMA.S_mo_187065.invariant, hi]
    · have hsub : (fun k : ℕ => (((k : ℤ), (0 : ℤ)) : ℤ × ℤ)) '' (↑(Finset.range N) : Set ℕ) ⊆
          OMA.S_mo_187065.lattice ⁻¹' frontier P := by
        rintro _ ⟨k, hk, rfl⟩
        have hk' : k < N := by simpa using hk
        have hk'' : (k : ℝ) < N := by exact_mod_cast hk'
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        rw [Set.mem_preimage, hfr, hint]
        refine ⟨?_, ?_⟩
        · rw [hP]
          simp only [OMA.S_mo_187065.lattice, Set.mem_prod, Set.mem_Icc]
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num <;> linarith
        · rintro ⟨-, h, -⟩
          simp [OMA.S_mo_187065.lattice] at h
      have hfin : (OMA.S_mo_187065.lattice ⁻¹' frontier P).Finite := by
        refine (Set.finite_Icc ((0 : ℤ), (0 : ℤ)) ((N : ℤ) + 1, (1 : ℤ))).subset ?_
        rintro ⟨a, b⟩ hab
        rw [Set.mem_preimage, hfr] at hab
        have hab' := hab.1
        rw [hP] at hab'
        simp only [OMA.S_mo_187065.lattice, Set.mem_prod, Set.mem_Icc] at hab'
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hab'
        refine ⟨Prod.mk_le_mk.2 ⟨?_, ?_⟩, Prod.mk_le_mk.2 ⟨?_, ?_⟩⟩
        · exact_mod_cast h1
        · exact_mod_cast h3
        · exact_mod_cast h2
        · exact_mod_cast h4
      have hcard := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_image_of_injective _ (by
        intro x y hxy
        simpa using hxy), Set.ncard_coe_finset, Finset.card_range] at hcard
      exact hcard
    · rw [hP, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
        Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero, ENNReal.ofReal_one, mul_one]
      calc (N : ENNReal) = ENNReal.ofReal (N : ℝ) := (ENNReal.ofReal_natCast N).symm
        _ ≤ ENNReal.ofReal ((N : ℝ) + 1) := ENNReal.ofReal_le_ofReal (by linarith)
