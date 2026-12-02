import OMAStatements.S_mo_242401
import Mathlib
open OMA.S_mo_242401
private lemma lower (t : ℝ) (ht : 1 ≤ t) (a c : ℤ) (hc : c ≠ 0) : 1 ≤ ‖(a:ℂ) - ((t:ℂ)*Complex.I)*c‖ := by
  have h := Complex.abs_im_le_norm ((a:ℂ) - ((t:ℂ)*Complex.I)*c)
  simp [Complex.sub_im, Complex.mul_im, Complex.mul_re, abs_mul] at h
  have hh : (1:ℝ) ≤ |(c:ℝ)| := by
    have hz : 0 < |c| := abs_pos.mpr hc
    exact_mod_cast (show (1:ℤ) ≤ |c| by omega)
  calc
    1 ≤ |t| * |(c:ℝ)| := one_le_mul_of_one_le_of_one_le (le_trans ht (le_abs_self _)) hh
    _ ≤ _ := by simpa [abs_mul, mul_comm] using h
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242401.main) := by
  intro H
  obtain ⟨C,p,hC,hp,h⟩ := H 2 (by decide)
  let e := min (C/2) (1/2 : ℝ)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have he1 : e ≤ 1/2 := min_le_right _ _
  have heC : e ≤ C/2 := min_le_left _ _
  let r : Fin 2 → ℂ := ![Complex.I, ((1+e:ℝ):ℂ)*Complex.I]
  have hd : disc 1 r = e^2 := by
    simp [disc, Fin.prod_univ_two, Finset.prod_filter, r, add_mul, abs_of_pos he]
  have hr : 1 ≤ reduced 1 r := by
    apply le_csInf
    · exact ⟨_, 1,0,0,1, Or.inl (by norm_num), rfl⟩
    rintro v ⟨a,b,c,d,hm,rfl⟩
    simp only [norm_one, one_mul, Fin.prod_univ_two]
    apply one_le_mul_of_one_le_of_one_le <;> change 1 ≤ max _ _
    · by_cases hc : c = 0
      · have hd' : d ≠ 0 := by rintro rfl; simp [hc] at hm
        exact le_max_of_le_right (by simpa [r] using lower 1 (by norm_num) b d hd')
      · exact le_max_of_le_left (by simpa [r] using lower 1 (by norm_num) a c hc)
    · by_cases hc : c = 0
      · have hd' : d ≠ 0 := by rintro rfl; simp [hc] at hm
        exact le_max_of_le_right (by simpa [r] using lower (1+e) (by linarith) b d hd')
      · exact le_max_of_le_left (by simpa [r] using lower (1+e) (by linarith) a c hc)
  have hh := h 1 r one_ne_zero (hd ▸ pow_ne_zero _ he.ne')
  rw [hd] at hh
  have hh' := Real.one_le_rpow hr hp.le
  nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hh'), mul_nonneg he.le (sub_nonneg.mpr he1)]
