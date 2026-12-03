import OMAStatements.S_arxiv_2508_17485

theorem cubic_constants_lift (z : ℂ) : ∃ y : RatFunc ℂ, (algebraMap ℂ (RatFunc ℂ) z)^3 + y^3 = 1 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (1-z^3) (by decide : 0 < 3)
  refine ⟨algebraMap ℂ (RatFunc ℂ) w, ?_⟩
  rw [← map_pow, ← map_pow, ← map_add, hw, add_sub_cancel, map_one]

theorem main_of_pred_proposition_3_2 (h : ∀ x y : RatFunc ℂ, x^3+y^3=1 → ∃ z : ℂ, algebraMap ℂ (RatFunc ℂ) z=x) : ∀ x : RatFunc ℂ, (∃ z : ℂ, algebraMap ℂ (RatFunc ℂ) z = x) ↔ ∃ y : RatFunc ℂ, x ^ 3 + y ^ 3 = 1 := by
  intro x
  constructor
  · rintro ⟨z, rfl⟩
    exact cubic_constants_lift z
  · rintro ⟨y, hy⟩
    exact h x y hy

namespace OMA.S_arxiv_2508_17485
end OMA.S_arxiv_2508_17485

namespace OMA.S_arxiv_2508_17485
end OMA.S_arxiv_2508_17485

namespace OMA.S_arxiv_2508_17485
end OMA.S_arxiv_2508_17485

namespace OMA.S_arxiv_2508_17485
end OMA.S_arxiv_2508_17485

namespace OMA.S_arxiv_2508_17485
end OMA.S_arxiv_2508_17485

lemma rat_cubic_clear (x y : RatFunc ℂ) (h : x^3+y^3=1) : x.num^3 * y.denom^3 + y.num^3*x.denom^3 = x.denom^3*y.denom^3 := by
  let f := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  have hx : f x.denom ≠ 0 := (map_ne_zero_iff f (RatFunc.algebraMap_injective ℂ)).2 x.denom_ne_zero
  have hy : f y.denom ≠ 0 := (map_ne_zero_iff f (RatFunc.algebraMap_injective ℂ)).2 y.denom_ne_zero
  have hh : (f x.num / f x.denom)^3 + (f y.num / f y.denom)^3 = 1 := by simpa only [f, RatFunc.num_div_denom] using h
  apply RatFunc.algebraMap_injective ℂ
  change f _ = f _
  simp only [map_add, map_mul, map_pow]
  field_simp [hx, hy] at hh
  linear_combination hh

namespace OMA.S_arxiv_2508_17485
end OMA.S_arxiv_2508_17485

namespace OMA.S_arxiv_2508_17485
end OMA.S_arxiv_2508_17485

namespace OMA.S_arxiv_2508_17485
end OMA.S_arxiv_2508_17485

namespace OMA.S_arxiv_2508_17485
end OMA.S_arxiv_2508_17485

namespace OMA.S_arxiv_2508_17485
lemma cubic_poly_fermat_constants (a b c : Polynomial ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (he : a ^ 3 + b ^ 3 = c ^ 3) :
    a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0 := by
  exact (@Polynomial.flt ℂ _ 3 (by omega) (by norm_num) a b c ha hb hc hab he)
end OMA.S_arxiv_2508_17485

namespace OMA.S_arxiv_2508_17485
lemma cubic_poly_nondegenerate (a b c : Polynomial ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hac : IsCoprime a c) (he : a^3+b^3=c^3) : a.natDegree = 0 ∧ c.natDegree = 0 := by
  rcases hac with ⟨u, v, huv⟩
  have hac' : IsCoprime a (-c) := by
    refine ⟨u, -v, ?_⟩
    simpa [mul_neg, neg_mul] using huv
  have h := cubic_poly_fermat_constants a (-c) (-b) ha (neg_ne_zero.mpr hc) (neg_ne_zero.mpr hb) hac' (by linear_combination he)
  simpa using And.intro h.1 h.2.1
end OMA.S_arxiv_2508_17485

theorem ratfunc_num_denom_coprime (x : RatFunc ℂ) : IsCoprime x.num x.denom := by
  exact RatFunc.isCoprime_num_denom x

namespace OMA.S_arxiv_2508_17485
lemma cubic_denom_pow_dvd (x y : RatFunc ℂ) (h : x^3+y^3=1) : x.denom^3 ∣ y.denom^3 := by
  have he := rat_cubic_clear x y h
  have hd : x.denom^3 ∣ x.num^3*y.denom^3 := by
    refine ⟨y.denom^3-y.num^3, ?_⟩
    linear_combination he
  have hc := x.isCoprime_num_denom.symm.pow (m := 3) (n := 3)
  exact hc.dvd_of_dvd_mul_left hd
end OMA.S_arxiv_2508_17485

lemma cubic_denom_pow_dvd (x y : RatFunc ℂ) (h : x^3+y^3=1) : x.denom^3 ∣ y.denom^3 := by
  have hc := rat_cubic_clear x y h
  have hcop : IsCoprime (x.denom ^ 3) (x.num ^ 3) := (x.isCoprime_num_denom.symm.pow_left).pow_right
  apply hcop.dvd_of_dvd_mul_left
  refine ⟨y.denom^3-y.num^3, ?_⟩
  linear_combination hc

lemma cubic_common_power (x y : RatFunc ℂ) (h : x^3+y^3=1) : x.denom^3 = y.denom^3 := by
  have hx := cubic_denom_pow_dvd x y h
  have hy := cubic_denom_pow_dvd y x (by rwa [add_comm])
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (y.monic_denom.pow 3) (x.monic_denom.pow 3) hy (Polynomial.natDegree_le_of_dvd hx (pow_ne_zero _ y.denom_ne_zero))

lemma cubic_reduced_eq (x y : RatFunc ℂ) (h : x^3+y^3=1) : x.num^3+y.num^3=x.denom^3 := by
  have hh := rat_cubic_clear x y h
  rw [← cubic_common_power x y h, ← add_mul] at hh
  exact mul_right_cancel₀ (pow_ne_zero 3 x.denom_ne_zero) hh

namespace OMA.S_arxiv_2508_17485

lemma ratconst_of_deg (x : RatFunc ℂ) (hn : x.num.natDegree = 0) (hd : x.denom.natDegree = 0) : ∃ z : ℂ, algebraMap ℂ (RatFunc ℂ) z = x := by
  refine ⟨x.num.coeff 0 / x.denom.coeff 0, ?_⟩
  have h₁ := Polynomial.eq_C_of_natDegree_eq_zero hn
  have h₂ := Polynomial.eq_C_of_natDegree_eq_zero hd
  conv_rhs => rw [← RatFunc.num_div_denom x, h₁, h₂]
  rw [map_div₀]
  rfl

end OMA.S_arxiv_2508_17485

namespace OMA.S_arxiv_2508_17485

lemma ratfunc_degrees_zero_of_cubic (x y : RatFunc ℂ) (h : x ^ 3 + y ^ 3 = 1) (hx : x.num ≠ 0) (hy : y.num ≠ 0) :
    x.num.natDegree = 0 ∧ x.denom.natDegree = 0 := by
  have he : x.num ^ 3 + y.num ^ 3 = x.denom ^ 3 := cubic_reduced_eq x y h
  have hc := cubic_poly_nondegenerate x.num y.num x.denom hx hy x.denom_ne_zero
    (ratfunc_num_denom_coprime x) he
  exact hc

end OMA.S_arxiv_2508_17485

open OMA.S_arxiv_2508_17485 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2508_17485.main := by
  apply main_of_pred_proposition_3_2
  intro x y h
  by_cases hx : x.num = 0
  · refine ⟨0, ?_⟩
    conv_rhs => rw [← RatFunc.num_div_denom x, hx]
    simp
  by_cases hy : y.num = 0
  · have hy0 : y = 0 := by
      rw [← RatFunc.num_div_denom y, hy]
      simp
    subst y
    have hd := congrArg Polynomial.natDegree (cubic_common_power x 0 h)
    simp [Polynomial.natDegree_pow] at hd
    have hn := congrArg Polynomial.natDegree (cubic_reduced_eq x 0 h)
    simp [Polynomial.natDegree_pow, hd] at hn
    exact ratconst_of_deg x (by omega) (by omega)
  obtain ⟨hn,hd⟩ := ratfunc_degrees_zero_of_cubic x y h hx hy
  exact ratconst_of_deg x hn hd
