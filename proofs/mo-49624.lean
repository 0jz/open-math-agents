import OMAStatements.S_mo_49624
import Mathlib

namespace W297B

open OMA.S_mo_49624

lemma energy_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) :
    0 ≤ energy A x := by
  unfold energy; positivity

lemma energy_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (c : ℂ) (x : Fin n → ℂ) :
    energy A (c • x) = ‖c‖ ^ 2 * energy A x := by
  simp [energy, Matrix.mulVec_smul, mul_pow, Finset.mul_sum]

lemma energy_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : energy A 0 = 0 := by
  simp [energy]

lemma energy_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ)
    (h : Matrix.mulVec A x ≠ 0) : 0 < energy A x := by
  rcases (energy_nonneg A x).lt_or_eq with h' | h'
  · exact h'
  · exfalso; apply h
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h'.symm
    funext i
    simpa using this i (Finset.mem_univ i)

lemma energy_cont {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Continuous (energy A) := by
  unfold energy
  have : Continuous (fun x : Fin n → ℂ => Matrix.mulVec A x) := (Matrix.mulVecLin A).continuous_of_finiteDimensional
  exact continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp this).norm.pow 2)

lemma comb_herm {n k : ℕ} (A : Fin k → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i, (A i).IsHermitian)
    (w : Fin k → ℝ) : star (combination A w) = combination A w := by
  unfold combination
  rw [star_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [star_smul, Matrix.star_eq_conjTranspose, (hA i).eq]
  simp [Complex.conj_ofReal]

lemma comb_smul {n k : ℕ} (A : Fin k → Matrix (Fin n) (Fin n) ℂ) (w : Fin k → ℝ) (r : ℝ) :
    combination A (fun i => r * w i) = (r : ℂ) • combination A w := by
  unfold combination
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_smul]; push_cast; rfl

end W297B

open W297B OMA.S_mo_49624 in
theorem OMA.solution : type_of% @OMA.S_mo_49624.main := by
  refine ⟨?_, ?_⟩
  · intro n k A hA
    constructor
    · rintro ⟨w, hw, hU⟩
      refine ⟨w, 1, hw, one_pos, ?_⟩
      rw [Matrix.mem_unitaryGroup_iff, comb_herm A hA] at hU
      simpa using hU
    · rintro ⟨w, t, hw, ht, hX⟩
      refine ⟨fun i => (Real.sqrt t)⁻¹ * w i, fun i => mul_pos (by positivity) (hw i), ?_⟩
      rw [Matrix.mem_unitaryGroup_iff, comb_herm A hA, comb_smul, smul_mul_smul_comm, hX, smul_smul]
      have hs : ((Real.sqrt t : ℝ) : ℂ)⁻¹ * ((Real.sqrt t : ℝ) : ℂ)⁻¹ * (t : ℂ) = 1 := by
        have h1 : ((Real.sqrt t : ℝ) : ℂ) * (Real.sqrt t : ℝ) = (t : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht.le]
        have h2 : ((Real.sqrt t : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.2 ht).ne'
        rw [← h1]; field_simp
      push_cast
      rw [hs, one_smul]
  · intro n p q P N
    constructor
    · intro h
      have hinj : ∀ x : Fin n → ℂ, Matrix.mulVec P x = 0 → x = 0 := by
        intro x hx
        by_contra hne
        have := h x hne
        have e0 : energy P x = 0 := by simp [energy, hx]
        linarith [energy_nonneg N x]
      refine ⟨hinj, ?_⟩
      let S := Metric.sphere (0 : Fin n → ℂ) 1
      have hSpos : ∀ y ∈ S, 0 < energy P y := by
        intro y hy
        apply energy_pos
        intro h0
        have := hinj y h0
        rw [this] at hy
        simp [S] at hy
      have hf : ∃ ρ0 : ℝ, ρ0 < 1 ∧ ∀ y ∈ S, energy N y / energy P y ≤ ρ0 := by
        by_cases hne : S.Nonempty
        · have hc : ContinuousOn (fun y => energy N y / energy P y) S :=
            ((energy_cont N).continuousOn).div (energy_cont P).continuousOn
              (fun y hy => (hSpos y hy).ne')
          obtain ⟨y0, hy0, hmax⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_isMaxOn hne hc
          refine ⟨energy N y0 / energy P y0, ?_, fun y hy => hmax hy⟩
          rw [div_lt_one (hSpos y0 hy0)]
          have hy0ne : y0 ≠ 0 := by
            rintro rfl; simp at hy0
          linarith [h y0 hy0ne]
        · refine ⟨0, one_pos, fun y hy => (hne ⟨y, hy⟩).elim⟩
      obtain ⟨ρ0, hρ1, hρ⟩ := hf
      refine ⟨max ρ0 0, le_max_right _ _, max_lt hρ1 one_pos, ?_⟩
      intro x
      by_cases hx : x = 0
      · subst hx; simp [energy_zero]
      · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
        set y := ((‖x‖⁻¹ : ℝ) : ℂ) • x with hy
        have hyS : y ∈ S := by
          simp only [S, mem_sphere_iff_norm, sub_zero, hy, norm_smul]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hxn)]
          field_simp
        have hxy : x = ((‖x‖ : ℝ) : ℂ) • y := by
          rw [hy, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hxn.ne', Complex.ofReal_one,
            one_smul]
        have hPy := hSpos y hyS
        have h1 : energy N y ≤ max ρ0 0 * energy P y := by
          have := hρ y hyS
          rw [div_le_iff₀ hPy] at this
          nlinarith [le_max_left ρ0 0]
        have eN : energy N x = ‖((‖x‖ : ℝ) : ℂ)‖ ^ 2 * energy N y := by rw [← energy_smul, ← hxy]
        have eP : energy P x = ‖((‖x‖ : ℝ) : ℂ)‖ ^ 2 * energy P y := by rw [← energy_smul, ← hxy]
        rw [eN, eP]
        have : 0 ≤ ‖((‖x‖ : ℝ) : ℂ)‖ ^ 2 := by positivity
        nlinarith
    · rintro ⟨hinj, ρ, _, hρ1, hρ⟩ x hx
      have hP : 0 < energy P x := energy_pos P x (fun h0 => hx (hinj x h0))
      have := hρ x
      nlinarith
