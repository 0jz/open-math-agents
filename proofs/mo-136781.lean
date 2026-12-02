import OMAStatements.S_mo_136781
import Mathlib

theorem OMA.W231.aux136781.{u} {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a b : ι → ℝ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∃ S : Finset ι,
      S.Nonempty ∧
      (∀ T : Finset ι, T.Nonempty → OMA.S_mo_136781.score a b γ T ≤ OMA.S_mo_136781.score a b γ S) ∧
      ∀ i ∈ S, ∀ j ∉ S, a j / b j ≤ a i / b i := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun T : Finset ι => T.Nonempty)) (OMA.S_mo_136781.score a b γ)
    ⟨{Classical.arbitrary ι}, by simp⟩
  have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2
  have hmax' : ∀ T : Finset ι, T.Nonempty →
      OMA.S_mo_136781.score a b γ T ≤ OMA.S_mo_136781.score a b γ S :=
    fun T hT => hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
  refine ⟨S, hSne, hmax', ?_⟩
  intro i hi j hj
  by_contra hlt
  rw [not_le] at hlt
  have hApos : 0 < ∑ k ∈ S, a k := Finset.sum_pos (fun k _ => ha k) hSne
  have hBpos : 0 < ∑ k ∈ S, b k := Finset.sum_pos (fun k _ => hb k) hSne
  have h1 := hmax' (insert j S) (Finset.insert_nonempty j S)
  simp only [OMA.S_mo_136781.score, Finset.sum_insert hj] at h1
  have hsa : ∑ k ∈ S.erase i, a k = (∑ k ∈ S, a k) - a i := Finset.sum_erase_eq_sub hi
  have hsb : ∑ k ∈ S.erase i, b k = (∑ k ∈ S, b k) - b i := Finset.sum_erase_eq_sub hi
  have hBi : 0 ≤ (∑ k ∈ S, b k) - b i := by
    rw [← hsb]; exact Finset.sum_nonneg (fun k _ => (hb k).le)
  generalize hA : ∑ k ∈ S, a k = A at *
  generalize hB : ∑ k ∈ S, b k = B at *
  have hP : 0 < B ^ γ := Real.rpow_pos_of_pos hBpos γ
  have hQ : 0 < (b j + B) ^ γ := Real.rpow_pos_of_pos (by linarith [hb j]) γ
  have hR : 0 ≤ (B - b i) ^ γ := Real.rpow_nonneg hBi γ
  have h1' : (a j + A) * B ^ γ ≤ A * (b j + B) ^ γ := by
    rwa [div_le_div_iff₀ hQ hP] at h1
  have h2' : (A - a i) * B ^ γ ≤ A * (B - b i) ^ γ := by
    by_cases he : (S.erase i).Nonempty
    · have h2 := hmax' (S.erase i) he
      simp only [OMA.S_mo_136781.score, hsa, hsb, hA, hB] at h2
      have hpos : 0 < B - b i := by
        rw [← hsb]; exact Finset.sum_pos (fun k _ => hb k) he
      rwa [div_le_div_iff₀ (Real.rpow_pos_of_pos hpos γ) hP] at h2
    · rw [Finset.not_nonempty_iff_eq_empty] at he
      rw [he, Finset.sum_empty] at hsa
      rw [← hsa, zero_mul]
      exact mul_nonneg hApos.le hR
  have hslope := (Real.strictConcaveOn_rpow hγ0 hγ1).slope_anti_adjacent
    (x := B - b i) (y := B) (z := b j + B) (Set.mem_Ici.mpr hBi)
    (Set.mem_Ici.mpr (by linarith [hb j])) (by linarith [hb i]) (by linarith [hb j])
  have e1 : b j + B - B = b j := by ring
  have e2 : B - (B - b i) = b i := by ring
  simp only [e1, e2] at hslope
  have hc : 0 < A / B ^ γ := div_pos hApos hP
  have s1 : a j / b j ≤ A / B ^ γ * (((b j + B) ^ γ - B ^ γ) / b j) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (hb j).le
    rw [div_mul_eq_mul_div, le_div_iff₀ hP]
    linarith
  have s2 : A / B ^ γ * ((B ^ γ - (B - b i) ^ γ) / b i) ≤ a i / b i := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (hb i).le
    rw [div_mul_eq_mul_div, div_le_iff₀ hP]
    linarith
  have s3 := mul_lt_mul_of_pos_left hslope hc
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_136781.main := @OMA.W231.aux136781
