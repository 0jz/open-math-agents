import OMAStatements.S_mo_302741

open Matrix Complex

namespace OMA.S_mo_302741

lemma unitNormRoot (z : ℂ) (hz : ‖z‖ = 1) {m : ℕ} (hm : 0 < m) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c ^ m = z := by
  let t : ℝ := z.arg / (m : ℝ)
  refine ⟨Complex.exp ((t : ℂ) * I), Complex.norm_exp_ofReal_mul_I t, ?_⟩
  rw [← Complex.exp_nat_mul]
  have he : (m : ℂ) * ((t : ℂ) * I) = (z.arg : ℂ) * I := by
    dsimp [t]
    push_cast
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    field_simp
  rw [he]
  have h := Complex.norm_mul_exp_arg_mul_I z
  simpa only [hz, Complex.ofReal_one, one_mul] using h

lemma normOneFromPower {z : ℂ} {m : ℕ} (hm : m ≠ 0) (h : z ^ m = 1) :
    ‖z‖ = 1 := by
  have hh := congrArg norm h
  rw [norm_pow, norm_one] at hh
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).mp hh

lemma unitaryDetNorm {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1) :
    ‖U.det‖ = 1 := by
  have he := congrArg Matrix.det hU
  rw [det_mul, det_conjTranspose, det_one, mul_comm, Complex.star_def,
    Complex.mul_conj, ← Complex.sq_norm] at he
  have hh : ‖U.det‖ ^ 2 = (1 : ℝ) := by exact_mod_cast he
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hh

lemma unitaryScale {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1)
    {c : ℂ} (hc : ‖c‖ = 1) : (c • U)ᴴ * (c • U) = 1 := by
  have hstar : star c * c = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hc]
    norm_num
  rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, hU, smul_smul, hstar, one_smul]

lemma congrScale {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    (c • U) * A * (c • U)ᵀ = c ^ 2 • (U * A * Uᵀ) := by
  rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]

end OMA.S_mo_302741

open OMA.S_mo_302741

theorem OMA.solution : type_of% @OMA.S_mo_302741.main := by
  intro n k hn hk A
  constructor
  · rintro ⟨U, d, hu, hd, hD⟩ ζ hζ
    have hUdet := unitaryDetNorm hu
    have hnz : U.det ≠ 0 := by
      intro he
      simp [he] at hUdet
    have hratio : ‖ζ / U.det‖ = 1 := by
      rw [norm_div, normOneFromPower (Nat.ne_of_gt hk) hζ, hUdet, div_one]
    obtain ⟨c, hc, hcPow⟩ := unitNormRoot (ζ / U.det) hratio hn
    let W := c • U
    have hwDet : W.det = ζ := by
      change (c • U).det = ζ
      rw [Matrix.det_smul, Fintype.card_fin, hcPow, div_mul_cancel₀ _ hnz]
    have hwD : W * A * Wᵀ = c ^ 2 • diagonal (fun i => (d i : ℂ)) := by
      change (c • U) * A * (c • U)ᵀ = _
      rw [congrScale, hD]
    refine ⟨W, d, c ^ 2, unitaryScale hu hc, hwDet, hd, by rw [norm_pow, hc, one_pow], hwD, ?_⟩
    have he := congrArg Matrix.det hwD
    rw [det_mul, det_mul, det_transpose, hwDet, det_smul, Fintype.card_fin] at he
    rw [← he]
    ring
  · intro h
    obtain ⟨W, d, p, hw, _, hd, hp, hD, _⟩ := h 1 (one_pow k)
    have hp' : ‖p⁻¹‖ = 1 := by rw [norm_inv, hp, inv_one]
    obtain ⟨c, hc, hcPow⟩ := unitNormRoot p⁻¹ hp' (by norm_num : 0 < (2 : ℕ))
    have hp0 : p ≠ 0 := by
      intro he
      simp [he] at hp
    refine ⟨c • W, d, unitaryScale hw hc, hd, ?_⟩
    rw [congrScale, hD, smul_smul, hcPow, inv_mul_cancel₀ hp0, one_smul]
