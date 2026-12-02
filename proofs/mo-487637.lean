import OMAStatements.S_mo_487637
import Mathlib


namespace W204x487637

lemma twist {P : Type} [Group P] (g : P ≃* P) (h1 : ∀ A, g A = A → A = 1)
    (h2 : ∀ B, ∃ A, g A * A⁻¹ = B) (x y : P) (h : g x = y * x * y⁻¹) : x = 1 := by
  obtain ⟨A, hA⟩ := h2 y
  have hf : g (A⁻¹ * x * A) = A⁻¹ * x * A := by
    rw [map_mul, map_mul, map_inv, h, ← hA]; group
  have h3 := h1 _ hf
  have hx : x = A * (A⁻¹ * x * A) * A⁻¹ := by group
  rw [hx, h3]; group

lemma conj_exists {K : Type} [Field K] [IsAlgClosed K] (a b c d ε : K)
    (hdet : a * d - b * c = 1) (htr : a + d = 2 * ε) (hε : ε * ε = 1) :
    (∃ y11 y12 y21 y22 : K, y11 * y22 - y12 * y21 = 1 ∧
      a * y11 + b * y21 = ε * y11 ∧ a * y12 + b * y22 = ε * (y11 + y12) ∧
      c * y11 + d * y21 = ε * y21 ∧ c * y12 + d * y22 = ε * (y21 + y22)) ∨
    (b = 0 ∧ c = 0 ∧ a = ε ∧ d = ε) := by
  have hd : d = 2 * ε - a := by linear_combination htr
  subst hd
  have hε0 : ε ≠ 0 := by
    intro h; rw [h] at hε; simp at hε
  by_cases hc : c = 0
  · subst hc
    have ha : a = ε := by
      have : (a - ε) * (a - ε) = 0 := by linear_combination (-1 : K) * hdet + hε
      have := mul_self_eq_zero.mp this
      linear_combination this
    subst ha
    by_cases hb : b = 0
    · right; exact ⟨hb, rfl, rfl, by ring⟩
    · left
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self ((a * b)⁻¹)
      have hs' : a * b * (s * s) = 1 := by
        rw [← hs]; exact mul_inv_cancel₀ (mul_ne_zero hε0 hb)
      refine ⟨a * b * s, 0, 0, s, ?_, ?_, ?_, ?_, ?_⟩
      · linear_combination hs'
      · ring
      · linear_combination (-(b * s)) * hε
      · ring
      · ring
  · left
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self ((-ε * c)⁻¹)
    have hs' : -ε * c * (s * s) = 1 := by
      rw [← hs]; exact mul_inv_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hε0) hc)
    refine ⟨ε * s * (a - ε), s, ε * s * c, 0, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination hs'
    · linear_combination (-(ε * s)) * hdet + (ε * s) * hε
    · linear_combination (ε * s - a * s) * hε
    · ring
    · linear_combination (-(c * s)) * hε

def U (K : Type) [Field K] : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨Matrix.of ![![1, 1], ![0, 1]], by simp [Matrix.det_fin_two]⟩

lemma Upow (K : Type) [Field K] (k : ℕ) :
    ((U K) ^ k).1 = Matrix.of ![![1, (k : K)], ![0, 1]] := by
  induction k with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma orderp {K : Type} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (A : Matrix.SpecialLinearGroup (Fin 2) K)
    (hp : A ^ p ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K))
    (hA : A ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)) :
    ∃ Y E : Matrix.SpecialLinearGroup (Fin 2) K,
      E ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) ∧ A * Y = E * Y * U K := by
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hp
  have hr2 : r ^ 2 = 1 := by simpa using hr
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A.1)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv1 : A.1.mulVec v = μ • v := by
    have := hv.apply_eq_smul
    simpa [Matrix.toLin'_apply] using this
  have hv0 : v ≠ 0 := hv.2
  have hpow : ∀ k : ℕ, (A.1 ^ k).mulVec v = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hv1, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  have h4 : μ ^ p = r := by
    have h5 := hpow p
    rw [← Matrix.SpecialLinearGroup.coe_pow, ← hrA] at h5
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    have h6 := congrFun h5 i
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply] at h6
    rcases h6 with h6 | h6
    · exact h6.symm
    · exact absurd h6 hi
  have hμ2 : μ * μ = 1 := by
    have h7 : (μ * μ - 1) ^ p = 0 := by
      rw [sub_pow_char, one_pow, mul_pow, h4, ← sq, hr2, sub_self]
    have := pow_eq_zero_iff (Fact.out (p := p.Prime)).ne_zero |>.mp h7
    linear_combination this
  have hdet0 : (A.1 - Matrix.scalar (Fin 2) μ).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, by
      rw [Matrix.sub_mulVec, hv1]
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]⟩
  have hA1 : A.1.det = 1 := A.2
  rw [Matrix.det_fin_two] at hdet0 hA1
  simp at hdet0
  have htr : A.1 0 0 + A.1 1 1 = 2 * μ := by
    linear_combination (-μ) * hdet0 + μ * hA1 + (μ - (A.1 0 0 + A.1 1 1)) * hμ2
  rcases conj_exists (A.1 0 0) (A.1 0 1) (A.1 1 0) (A.1 1 1) μ hA1 htr hμ2 with
    ⟨y11, y12, y21, y22, hY, e1, e2, e3, e4⟩ | ⟨hb, hc, ha, hd⟩
  · refine ⟨⟨Matrix.of ![![y11, y12], ![y21, y22]], by rw [Matrix.det_fin_two]; simpa using hY⟩,
      ⟨Matrix.of ![![μ, 0], ![0, μ]], by rw [Matrix.det_fin_two]; simpa using hμ2⟩, ?_, ?_⟩
    · refine Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨μ, by simpa [sq] using hμ2, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · apply Subtype.ext
      show (A.1 * Matrix.of ![![y11, y12], ![y21, y22]] : Matrix (Fin 2) (Fin 2) K) =
        Matrix.of ![![μ, 0], ![0, μ]] * Matrix.of ![![y11, y12], ![y21, y22]] *
          Matrix.of ![![1, 1], ![0, 1]]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first
          | linear_combination e1
          | linear_combination e2
          | linear_combination e3
          | linear_combination e4
  · exfalso
    apply hA
    refine Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨μ, by simpa [sq] using hμ2, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

end W204x487637

theorem OMA.solution : type_of% @OMA.S_mo_487637.main := by
  intro K _ _ hchar
  rintro ⟨g, h1, h2⟩
  haveI : CharP K (ringChar K) := ringChar.charP K
  have hp : (ringChar K).Prime := (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hchar
  haveI : Fact (ringChar K).Prime := ⟨hp⟩
  have hU : W204x487637.U K ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) := by
    intro h
    obtain ⟨r, _, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
    have := congrFun (congrFun hr 0) 1
    simp [W204x487637.U] at this
  have hUp : (W204x487637.U K) ^ (ringChar K) = 1 := by
    apply Subtype.ext
    rw [W204x487637.Upow]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hu1 : (QuotientGroup.mk (W204x487637.U K) :
      Matrix.SpecialLinearGroup (Fin 2) K ⧸ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K))
      ≠ 1 := by
    intro h
    exact hU ((QuotientGroup.eq_one_iff _).mp h)
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (g (QuotientGroup.mk (W204x487637.U K)))
  have hAp : A ^ (ringChar K) ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hA, ← map_pow, ← QuotientGroup.mk_pow,
      hUp, QuotientGroup.mk_one, map_one]
  have hAn : A ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) := by
    intro h
    rw [← QuotientGroup.eq_one_iff, hA] at h
    exact hu1 (g.injective (h.trans (map_one g).symm))
  obtain ⟨Y, E, hE, hAY⟩ := W204x487637.orderp (ringChar K) A hAp hAn
  have hAe : A = E * Y * W204x487637.U K * Y⁻¹ := by
    rw [← hAY]; group
  have hconj : g (QuotientGroup.mk (W204x487637.U K)) =
      (QuotientGroup.mk Y : Matrix.SpecialLinearGroup (Fin 2) K ⧸
        Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)) *
        QuotientGroup.mk (W204x487637.U K) * (QuotientGroup.mk Y)⁻¹ := by
    rw [← hA, hAe, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff E).mpr hE, one_mul, QuotientGroup.mk_inv]
  exact hu1 (W204x487637.twist g h1 h2 _ _ hconj)
