import OMAStatements.S_arxiv_2605_30823
import Mathlib

open OMA.S_arxiv_2605_30823 Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30823.main := by
  intro n A hA b d hd c
  dsimp only
  set α : ℝ := b ⬝ᵥ A⁻¹ *ᵥ b
  set β : ℝ := b ⬝ᵥ A⁻¹ *ᵥ d
  set γ : ℝ := d ⬝ᵥ A⁻¹ *ᵥ d
  set η : ℝ := 1 - α + β ^ 2 / γ
  have hAinv : A⁻¹.PosDef := hA.inv
  have hγ : 0 < γ := by
    have := hAinv.dotProduct_mulVec_pos hd
    simpa [γ] using this
  have hAsym : Aᵀ = A := by
    have := hA.1
    simpa [Matrix.IsHermitian] using this
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hip_sym : ∀ x y : Fin n → ℝ, x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
    intro x y
    calc x ⬝ᵥ A *ᵥ y = x ᵥ* A ⬝ᵥ y := Matrix.dotProduct_mulVec x A y
      _ = (Aᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
      _ = (A *ᵥ x) ⬝ᵥ y := by rw [hAsym]
      _ = y ⬝ᵥ A *ᵥ x := dotProduct_comm _ _
  have hip_nonneg : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ A *ᵥ x := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · exact (by simpa using hA.dotProduct_mulVec_pos hx : 0 < x ⬝ᵥ A *ᵥ x).le
  set u : Fin n → ℝ := A⁻¹ *ᵥ d
  set v : Fin n → ℝ := A⁻¹ *ᵥ b
  have hAu : A *ᵥ u = d := by simp [u, Matrix.mulVec_mulVec, hAAinv]
  have hAv : A *ᵥ v = b := by simp [v, Matrix.mulVec_mulVec, hAAinv]
  have huu : u ⬝ᵥ A *ᵥ u = γ := by rw [hAu, dotProduct_comm]
  have hvv : v ⬝ᵥ A *ᵥ v = α := by rw [hAv, dotProduct_comm]
  have huv : u ⬝ᵥ A *ᵥ v = β := by rw [hAv, dotProduct_comm]
  have hvu : v ⬝ᵥ A *ᵥ u = β := by rw [hip_sym, huv]
  set w : Fin n → ℝ := v - (β / γ) • u
  have hAw : A *ᵥ w = b - (β / γ) • d := by
    simp [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hAv, hAu]
  have huw : u ⬝ᵥ A *ᵥ w = 0 := by
    simp only [hAw, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h1 : u ⬝ᵥ b = β := by rw [← hAv]; exact huv
    have h2 : u ⬝ᵥ d = γ := by rw [← hAu]; exact huu
    rw [h1, h2]
    field_simp [hγ.ne']
    ring
  have hwu : w ⬝ᵥ A *ᵥ u = 0 := by rw [hip_sym, huw]
  have hww : w ⬝ᵥ A *ᵥ w = 1 - η := by
    simp only [w, hAw, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul,
               smul_eq_mul]
    have hvb : v ⬝ᵥ b = α := by rw [← hAv]; exact hvv
    have hvd : v ⬝ᵥ d = β := by rw [← hAu]; exact hvu
    have hub : u ⬝ᵥ b = β := by rw [← hAv]; exact huv
    have hud : u ⬝ᵥ d = γ := by rw [← hAu]; exact huu
    rw [hvb, hvd, hub, hud]
    dsimp [η]
    field_simp [hγ.ne']
    ring
  have hq_decomp : ∀ y : Fin n → ℝ, d ⬝ᵥ y = 0 →
      d ⬝ᵥ ((c / γ) • u + y) = c ∧
      q A b ((c / γ) • u + y) =
        c ^ 2 / γ + y ⬝ᵥ A *ᵥ y - (c * β / γ + w ⬝ᵥ A *ᵥ y) ^ 2 := by
    intro y hy
    have huy : u ⬝ᵥ A *ᵥ y = 0 := by rw [hip_sym, hAu, dotProduct_comm]; exact hy
    have hyu : y ⬝ᵥ A *ᵥ u = 0 := by rw [hAu, dotProduct_comm]; exact hy
    have hwy : w ⬝ᵥ A *ᵥ y = b ⬝ᵥ y := by
      rw [hip_sym, hAw, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm y b,
          dotProduct_comm y d, hy, mul_zero, sub_zero]
    constructor
    · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hy, add_zero]
      have hud : d ⬝ᵥ u = γ := rfl
      rw [hud]
      field_simp [hγ.ne']
    · unfold q
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
                 smul_dotProduct, dotProduct_smul, smul_eq_mul, huu, huy, hyu]
      have hbu : b ⬝ᵥ u = β := rfl
      have hby : b ⬝ᵥ y = w ⬝ᵥ A *ᵥ y := hwy.symm
      rw [hbu, hby]
      field_simp [hγ.ne']
      ring
  have hval_eval : ∀ t : ℝ,
      q A b ((c / γ) • u + t • w) ∈ values A b d c ∧
      q A b ((c / γ) • u + t • w) =
        η * (1 - η) * t ^ 2 - 2 * (c * β * (1 - η) / γ) * t +
          (c ^ 2 / γ - (c * β / γ) ^ 2) := by
    intro t
    have hdw : d ⬝ᵥ (t • w) = 0 := by
      rw [dotProduct_smul, smul_eq_mul, ← hAu, dotProduct_comm, hwu, mul_zero]
    obtain ⟨hmem, hqeq⟩ := hq_decomp (t • w) hdw
    refine ⟨⟨(c / γ) • u + t • w, hmem, rfl⟩, ?_⟩
    rw [hqeq]
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hww]
    ring
  have hlower_pos : 0 < η → IsLeast (values A b d c) (c ^ 2 * (1 - α) / (γ * (1 - α) + β ^ 2)) := by
    intro hη
    have hden_eq : γ * (1 - α) + β ^ 2 = γ * η := by
      dsimp [η]; field_simp [hγ.ne']
    constructor
    · by_cases hw0 : w = 0
      · have hη1 : η = 1 := by
          have : w ⬝ᵥ A *ᵥ w = 0 := by simp [hw0]
          linarith [hww]
        have hval := hval_eval 0
        refine ⟨(c / γ) • u + (0 : ℝ) • w, ?_, ?_⟩
        · have hdw : d ⬝ᵥ ((0 : ℝ) • w) = 0 := by simp
          exact (hq_decomp _ hdw).1
        · rw [hval.2, hden_eq, hη1]
          have hαeq : 1 - α = 1 - β ^ 2 / γ := by dsimp [η] at hη1; linarith
          rw [hαeq]
          field_simp [hγ.ne']
          ring
      · set t0 : ℝ := c * β / (γ * η)
        have hval := hval_eval t0
        refine ⟨(c / γ) • u + t0 • w, ?_, ?_⟩
        · have hdw : d ⬝ᵥ (t0 • w) = 0 := by
            rw [dotProduct_smul, smul_eq_mul, ← hAu, dotProduct_comm, hwu, mul_zero]
          exact (hq_decomp _ hdw).1
        · rw [hval.2, hden_eq]
          have hαeq : 1 - α = η - β ^ 2 / γ := by dsimp [η]; ring
          rw [hαeq]
          dsimp [t0]
          field_simp [hγ.ne', hη.ne']
          ring
    · rintro _ ⟨x, hx, rfl⟩
      set y : Fin n → ℝ := x - (c / γ) • u
      have hdy : d ⬝ᵥ y = 0 := by
        simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        have hud : d ⬝ᵥ u = γ := rfl
        rw [hx, hud]
        field_simp [hγ.ne']
        ring
      have hxeq : x = (c / γ) • u + y := by simp [y]
      rw [hxeq, (hq_decomp y hdy).2, hden_eq]
      by_cases hw0 : w = 0
      · have hη1 : η = 1 := by
          have : w ⬝ᵥ A *ᵥ w = 0 := by simp [hw0]
          linarith [hww]
        have hwy0 : w ⬝ᵥ A *ᵥ y = 0 := by simp [hw0]
        have hyy := hip_nonneg y
        have hαeq : 1 - α = 1 - β ^ 2 / γ := by dsimp [η] at hη1; linarith
        rw [hwy0, hη1, hαeq]
        have heq : c ^ 2 / γ - (c * β / γ + 0) ^ 2 = c ^ 2 * (1 - β ^ 2 / γ) / (γ * 1) := by
          field_simp [hγ.ne']; ring
        linarith
      · set r : ℝ := 1 - η
        have hr_pos : 0 < r := by
          have : 0 < w ⬝ᵥ A *ᵥ w := by simpa using hA.dotProduct_mulVec_pos hw0
          linarith [hww]
        set t : ℝ := (w ⬝ᵥ A *ᵥ y) / r
        set z : Fin n → ℝ := y - t • w
        have hzz : 0 ≤ z ⬝ᵥ A *ᵥ z := hip_nonneg z
        have hyy_eq : y ⬝ᵥ A *ᵥ y = z ⬝ᵥ A *ᵥ z + t ^ 2 * r := by
          have h1 : z ⬝ᵥ A *ᵥ z =
              y ⬝ᵥ A *ᵥ y - 2 * t * (w ⬝ᵥ A *ᵥ y) + t ^ 2 * (w ⬝ᵥ A *ᵥ w) := by
            simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
                       smul_dotProduct, dotProduct_smul, smul_eq_mul]
            rw [hip_sym y w]
            ring
          have hwy_eq : w ⬝ᵥ A *ᵥ y = t * r := by
            dsimp [t]; field_simp [hr_pos.ne']
          rw [h1, hww, hwy_eq]
          change y ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ y - 2 * t * (t * r) + t ^ 2 * r + t ^ 2 * r
          ring
        have hwy_eq : w ⬝ᵥ A *ᵥ y = t * r := by dsimp [t]; field_simp [hr_pos.ne']
        rw [hyy_eq, hwy_eq]
        have hαeq : 1 - α = η - β ^ 2 / γ := by dsimp [η]; ring
        rw [hαeq]
        have hsq : 0 ≤ η * r * (t - c * β / (γ * η)) ^ 2 := by positivity
        have hid : c ^ 2 / γ + (z ⬝ᵥ A *ᵥ z + t ^ 2 * r) - (c * β / γ + t * r) ^ 2 -
            c ^ 2 * (η - β ^ 2 / γ) / (γ * η) =
            z ⬝ᵥ A *ᵥ z + η * r * (t - c * β / (γ * η)) ^ 2 := by
          have : r = 1 - η := rfl
          field_simp [hγ.ne', hη.ne']
          rw [this]
          ring
        linarith
  have hlower_zero : η = 0 ∧ β * c = 0 → IsLeast (values A b d c) (c ^ 2 / γ) := by
    rintro ⟨hη0, hβc⟩
    have hww1 : w ⬝ᵥ A *ᵥ w = 1 := by linarith [hww]
    constructor
    · have hval := hval_eval 0
      refine ⟨(c / γ) • u + (0 : ℝ) • w, ?_, ?_⟩
      · have hdw : d ⬝ᵥ ((0 : ℝ) • w) = 0 := by simp
        exact (hq_decomp _ hdw).1
      · rw [hval.2, hη0]
        have hcβ : c * β = 0 := by linarith
        rw [hcβ]
        simp
    · rintro _ ⟨x, hx, rfl⟩
      set y : Fin n → ℝ := x - (c / γ) • u
      have hdy : d ⬝ᵥ y = 0 := by
        simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        have hud : d ⬝ᵥ u = γ := rfl
        rw [hx, hud]
        field_simp [hγ.ne']
        ring
      have hxeq : x = (c / γ) • u + y := by simp [y]
      rw [hxeq, (hq_decomp y hdy).2]
      have hcβ : c * β = 0 := by linarith
      rw [hcβ, zero_div, zero_add]
      set t : ℝ := w ⬝ᵥ A *ᵥ y
      set z : Fin n → ℝ := y - t • w
      have hzz : 0 ≤ z ⬝ᵥ A *ᵥ z := hip_nonneg z
      have h1 : z ⬝ᵥ A *ᵥ z = y ⬝ᵥ A *ᵥ y - t ^ 2 := by
        simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
                   smul_dotProduct, dotProduct_smul, smul_eq_mul, hww1]
        rw [hip_sym y w]
        dsimp [t]
        ring
      linarith
  refine ⟨hγ, ?_, hlower_pos, hlower_zero⟩
  constructor
  · intro hbdd
    by_contra hnot
    push Not at hnot
    obtain ⟨hη_le, hcase⟩ := hnot
    obtain ⟨B, hB⟩ := hbdd
    rcases lt_or_eq_of_le hη_le with hη_neg | hη_eq
    · have h1m : 0 < 1 - η := by linarith
      set a2 : ℝ := -(η * (1 - η))
      have ha2 : 0 < a2 := by dsimp [a2]; nlinarith
      set a1 : ℝ := 2 * (c * β * (1 - η) / γ)
      set a0 : ℝ := c ^ 2 / γ - (c * β / γ) ^ 2
      set t : ℝ := max 1 ((|a1| + |a0| + |B| + 1) / a2)
      have ht1 : 1 ≤ t := le_max_left _ _
      have ht2 : (|a1| + |a0| + |B| + 1) / a2 ≤ t := le_max_right _ _
      have hmem := (hval_eval t).1
      have hge := hB hmem
      rw [(hval_eval t).2] at hge
      have hlt : a2 * t ^ 2 > |a1| * t + |a0| + |B| := by
        have h1 : |a1| + |a0| + |B| + 1 ≤ a2 * t := by
          have := (div_le_iff₀ ha2).mp ht2; linarith
        have h2 : (|a1| + |a0| + |B| + 1) * t ≤ a2 * t ^ 2 := by
          nlinarith
        have h3 : |a0| + |B| ≤ (|a0| + |B|) * t := by nlinarith [abs_nonneg a0, abs_nonneg B]
        nlinarith [abs_nonneg a1]
      have hbound : -a2 * t ^ 2 - a1 * t + a0 < B := by
        have ha1' : -a1 * t ≤ |a1| * t := by
          have := neg_le_abs a1; nlinarith
        have ha0' : a0 ≤ |a0| := le_abs_self a0
        have hB' : -|B| ≤ B := neg_abs_le B
        linarith
      dsimp [a2, a1, a0] at hbound
      linarith
    · have hβc_ne : β * c ≠ 0 := hcase hη_eq
      set slope : ℝ := 2 * (c * β / γ)
      have hslope_ne : slope ≠ 0 := by
        dsimp [slope]
        have : c * β ≠ 0 := by rwa [mul_comm]
        exact mul_ne_zero (by norm_num) (div_ne_zero this hγ.ne')
      set a0 : ℝ := c ^ 2 / γ - (c * β / γ) ^ 2
      set t : ℝ := (a0 - B + 1) / slope
      have hmem := (hval_eval t).1
      have hge := hB hmem
      rw [(hval_eval t).2, hη_eq] at hge
      have hsimp : 0 * (1 - 0) * t ^ 2 - 2 * (c * β * (1 - 0) / γ) * t + a0 = B - 1 := by
        have h1 : 2 * (c * β * (1 - 0) / γ) = slope := by dsimp [slope]; ring
        rw [h1]
        dsimp [t]
        field_simp [hslope_ne]
        ring
      dsimp [a0] at hsimp
      linarith
  · rintro (hη | h0)
    · exact (hlower_pos hη).bddBelow
    · exact (hlower_zero h0).bddBelow
