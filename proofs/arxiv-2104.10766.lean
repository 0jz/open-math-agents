import OMAStatements.S_arxiv_2104_10766

private lemma isStarNormal_algebraMap_sub {A : Type*} [CStarAlgebra A] (z : ℂ) (b : A)
    [IsStarNormal b] : IsStarNormal (algebraMap ℂ A z - b) := by
  refine ⟨?_⟩
  unfold Commute SemiconjBy
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [star_sub, star_smul, star_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, smul_sub, smul_smul, mul_comm z (star z), star_comm_self' b]
  abel

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_10766.main := by
  intro A _ a b _ z hz
  by_cases hzb : z ∈ spectrum ℂ b
  · rw [Metric.infDist_zero_of_mem hzb]
    exact norm_nonneg _
  · have hsub : Nontrivial A := by
      by_contra hnt
      rw [not_nontrivial_iff_subsingleton] at hnt
      have hu : IsUnit (algebraMap ℂ A z - a) := isUnit_of_subsingleton _
      exact hz hu
    have hunit : IsUnit (algebraMap ℂ A z - b) := by
      simpa [spectrum.mem_iff, resolventSet] using hzb
    obtain ⟨u, hu⟩ := hunit
    haveI : IsStarNormal (u : A) := by
      rw [hu]
      exact isStarNormal_algebraMap_sub z b
    have hnorm_le : ‖(↑u⁻¹ : A)‖⁻¹ ≤ ‖a - b‖ := by
      by_contra hlt
      push_neg at hlt
      have hdiff : ‖(algebraMap ℂ A z - a) - (u : A)‖ < ‖(↑u⁻¹ : A)‖⁻¹ := by
        have hsub_eq : (algebraMap ℂ A z - a) - (u : A) = -(a - b) := by
          rw [hu]
          abel
        rw [hsub_eq, norm_neg]
        exact hlt
      have hu_a : IsUnit (algebraMap ℂ A z - a) :=
        ⟨Units.ofNearby u (algebraMap ℂ A z - a) hdiff, rfl⟩
      exact hz hu_a
    have hne : (spectrum ℂ b).Nonempty := spectrum.nonempty b
    have hpos : 0 < Metric.infDist z (spectrum ℂ b) := by
      rw [lt_iff_le_and_ne]
      refine ⟨Metric.infDist_nonneg, ?_⟩
      intro h0
      have hmem_cl : z ∈ closure (spectrum ℂ b) :=
        (Metric.mem_closure_iff_infDist_zero hne).mpr h0.symm
      rw [(spectrum.isClosed b).closure_eq] at hmem_cl
      exact hzb hmem_cl
    have hinv_le : ‖(↑u⁻¹ : A)‖ ≤ (Metric.infDist z (spectrum ℂ b))⁻¹ := by
      have hsr : spectralRadius ℂ (↑u⁻¹ : A) = ‖(↑u⁻¹ : A)‖₊ :=
        IsStarNormal.spectralRadius_eq_nnnorm (↑u⁻¹ : A)
      have hsr_le : spectralRadius ℂ (↑u⁻¹ : A) ≤
          ENNReal.ofReal (Metric.infDist z (spectrum ℂ b))⁻¹ := by
        rw [spectralRadius]
        refine iSup₂_le fun w hw => ?_
        have hw0 : w ≠ 0 := by
          intro h0
          subst h0
          have : IsUnit (algebraMap ℂ A 0 - (↑u⁻¹ : A)) := by
            rw [map_zero, zero_sub]
            exact u⁻¹.isUnit.neg
          exact hw this
        let wu : ℂˣ := Units.mk0 w hw0
        have hwinv : (↑wu⁻¹ : ℂ) ∈ spectrum ℂ (u : A) :=
          (spectrum.inv_mem_iff (r := wu⁻¹) (a := u)).mpr (by simpa [wu] using hw)
        have hzw : z - w⁻¹ ∈ spectrum ℂ b := by
          intro hu_zw
          apply hwinv
          change IsUnit (algebraMap ℂ A (↑wu⁻¹ : ℂ) - (u : A))
          have heq : algebraMap ℂ A (↑wu⁻¹ : ℂ) - (u : A) = -(algebraMap ℂ A (z - w⁻¹) - b) := by
            rw [hu, map_sub]
            change algebraMap ℂ A w⁻¹ - (algebraMap ℂ A z - b) = -(algebraMap ℂ A z - algebraMap ℂ A w⁻¹ - b)
            abel
          rw [heq]
          exact hu_zw.neg
        have hd : Metric.infDist z (spectrum ℂ b) ≤ ‖w‖⁻¹ := by
          calc
            Metric.infDist z (spectrum ℂ b) ≤ dist z (z - w⁻¹) := Metric.infDist_le_dist_of_mem hzw
            _ = ‖w⁻¹‖ := by simp
            _ = ‖w‖⁻¹ := norm_inv w
        have hw_le : ‖w‖ ≤ (Metric.infDist z (spectrum ℂ b))⁻¹ := by
          have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
          exact (le_inv_comm₀ hpos hwpos).mp hd
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
        exact ENNReal.ofReal_le_ofReal hw_le
      rw [hsr] at hsr_le
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsr_le
      simpa [ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le)] using hreal
    have hnorm_pos : 0 < ‖(↑u⁻¹ : A)‖ := by
      refine norm_pos_iff.mpr fun h0 => ?_
      have h10 : (1 : A) = 0 := by
        calc
          (1 : A) = (u : A) * (↑u⁻¹ : A) := (Units.mul_inv u).symm
          _ = (u : A) * 0 := by rw [h0]
          _ = 0 := mul_zero _
      exact one_ne_zero h10
    have hd_le : Metric.infDist z (spectrum ℂ b) ≤ ‖(↑u⁻¹ : A)‖⁻¹ :=
      (le_inv_comm₀ hpos hnorm_pos).mpr hinv_le
    exact hd_le.trans hnorm_le
