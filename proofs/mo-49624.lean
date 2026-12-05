import OMAStatements.S_mo_49624

open Matrix
open scoped Matrix BigOperators

namespace OM49624

open OMA.S_mo_49624

lemma comb_hermitian {n k : ℕ} (A : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i, (A i).IsHermitian) (w : Fin k → ℝ) : (combination A w).IsHermitian := by
  change (combination A w)ᴴ = combination A w
  simp only [combination, conjTranspose_sum, conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, fun i => (hA i).eq]

lemma comb_scale {n k : ℕ} (A : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (a : ℝ) (w : Fin k → ℝ) :
    combination A (fun i => a * w i) = (a : ℂ) • combination A w := by
  simp only [combination, Finset.smul_sum, Complex.ofReal_mul, mul_smul]

lemma en_cont {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Continuous (energy A) := by
  unfold energy Matrix.mulVec dotProduct
  fun_prop

lemma en_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) :
    0 ≤ energy A x := by
  unfold energy
  positivity

lemma en_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) :
    energy A x = 0 ↔ A *ᵥ x = 0 := by
  constructor
  · intro h
    funext i
    have hi : ‖(A *ᵥ x) i‖ ^ 2 ≤ energy A x :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖(A *ᵥ x) j‖) (Finset.mem_univ i)
    rw [h] at hi
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((A *ᵥ x) i)] : ‖(A *ᵥ x) i‖ = 0)
  · intro h
    simp [energy, h]

lemma en_scale {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (a : ℂ) (x : Fin n → ℂ) :
    energy A (a • x) = ‖a‖ ^ 2 * energy A x := by
  simp only [energy, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    Finset.mul_sum]

lemma normed {n : ℕ} {x : Fin n → ℂ} (hx : x ≠ 0) :
    (↑‖x‖ : ℂ)⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg x)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

lemma energy_bound {n p q : ℕ} (P : Matrix (Fin p) (Fin n) ℂ) (N : Matrix (Fin q) (Fin n) ℂ)
    (h : ∀ x : Fin n → ℂ, x ≠ 0 → 0 < energy P x - energy N x) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x, energy N x ≤ ρ * energy P x := by
  let S := Metric.sphere (0 : Fin n → ℂ) 1
  have hnz {x} (hx : x ∈ S) : x ≠ 0 := by
    intro he
    simp [S, he] at hx
  have hP {x} (hx : x ∈ S) : 0 < energy P x := by
    linarith [h x (hnz hx), en_nonneg N x]
  by_cases hs : S.Nonempty
  · let f := fun x => energy N x / energy P x
    have hc : ContinuousOn f S :=
      (en_cont N).continuousOn.div (en_cont P).continuousOn (fun _ hx => (hP hx).ne')
    obtain ⟨y, hy, hmax⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_isMaxOn hs hc
    refine ⟨f y, div_nonneg (en_nonneg N y) (hP hy).le, (div_lt_one (hP hy)).mpr ?_, ?_⟩
    · exact sub_pos.mp (h y (hnz hy))
    · intro x
      by_cases hx : x = 0
      · simp [hx, energy]
      let a : ℂ := (↑‖x‖)⁻¹
      have hz : a • x ∈ S := normed hx
      have hb : energy N (a • x) ≤ f y * energy P (a • x) :=
        (div_le_iff₀ (hP hz)).mp (hmax hz)
      rw [en_scale, en_scale, ← mul_left_comm] at hb
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast (norm_ne_zero_iff.mpr hx))
      exact (mul_le_mul_iff_of_pos_left (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha))).mp hb
  · refine ⟨0, le_rfl, zero_lt_one, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, energy]
    exact (hs ⟨_, normed hx⟩).elim

end OM49624

open OMA.S_mo_49624 OM49624

theorem OMA.solution : type_of% @OMA.S_mo_49624.main := by
  constructor
  · intro n k A hA
    constructor
    · rintro ⟨w, hw, hU⟩
      rw [mem_unitaryGroup_iff'] at hU
      change (combination A w)ᴴ * combination A w = 1 at hU
      rw [(comb_hermitian A hA w).eq] at hU
      exact ⟨w, 1, hw, one_pos, by simpa using hU⟩
    · rintro ⟨w, t, hw, ht, he⟩
      let a := (Real.sqrt t)⁻¹
      have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr ht)
      have hscale : (a : ℂ) * (a : ℂ) * (t : ℂ) = 1 := by
        have h : a * a * t = 1 := by
          rw [← pow_two, show a ^ 2 = t⁻¹ by simp [a, inv_pow, Real.sq_sqrt ht.le]]
          exact inv_mul_cancel₀ ht.ne'
        exact_mod_cast h
      refine ⟨fun i => a * w i, fun i => mul_pos ha (hw i), ?_⟩
      rw [mem_unitaryGroup_iff']
      change (combination A _)ᴴ * combination A _ = 1
      rw [(comb_hermitian A hA _).eq, comb_scale, smul_mul_assoc, mul_smul_comm, he]
      simp only [smul_smul, ← mul_assoc, hscale, one_smul]
  · intro n p q P N
    constructor
    · intro h
      refine ⟨?_, energy_bound P N h⟩
      intro x hx
      by_contra hn
      have hz := (en_zero P x).mpr hx
      linarith [h x hn, en_nonneg N x]
    · rintro ⟨hP, ρ, _, hρ, hdom⟩ x hx
      have hp : 0 < energy P x :=
        lt_of_le_of_ne (en_nonneg P x) (Ne.symm (fun he => hx (hP x ((en_zero P x).mp he))))
      apply sub_pos.mpr
      calc
        energy N x ≤ ρ * energy P x := hdom x
        _ < 1 * energy P x := mul_lt_mul_of_pos_right hρ hp
        _ = energy P x := one_mul _
