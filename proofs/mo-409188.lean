import OMAStatements.S_mo_409188
import Mathlib

noncomputable section

namespace OMA.S_mo_409188

private lemma rho_nonneg (g : H) : 0 ≤ rho g := by
  unfold rho
  positivity

private lemma rho_eq_zero_iff (g : H) : rho g = 0 ↔ g = 0 := by
  rcases g with ⟨x, y, z⟩
  constructor
  · intro h
    unfold rho at h
    have h1 : (x ^ 2 + y ^ 2) ^ 2 = 0 := by nlinarith [sq_nonneg (x ^ 2 + y ^ 2), sq_nonneg z]
    have h2 : z ^ 2 = 0 := by nlinarith [sq_nonneg (x ^ 2 + y ^ 2), sq_nonneg z]
    have hxy : x ^ 2 + y ^ 2 = 0 := sq_eq_zero_iff.mp h1
    have hx : x = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x, sq_nonneg y])
    have hy : y = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x, sq_nonneg y])
    have hz : z = 0 := sq_eq_zero_iff.mp h2
    subst hx; subst hy; subst hz
    rfl
  · intro h
    rw [h]
    simp [rho]

private lemma hmul_hinv_eq_zero_iff (a b : H) : hmul (hinv a) b = 0 ↔ a = b := by
  rcases a with ⟨x1, y1, z1⟩
  rcases b with ⟨x2, y2, z2⟩
  change (-x1 + x2, -y1 + y2, -z1 + z2 + (-x1 * y2 - -y1 * x2) / 2) = (0, 0, 0) ↔
    (x1, y1, z1) = (x2, y2, z2)
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy, hz⟩
    have hx' : x1 = x2 := by linarith
    have hy' : y1 = y2 := by linarith
    subst hx'; subst hy'
    exact ⟨rfl, rfl, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by ring, by ring, by ring⟩

private lemma kdist_zero_mul_le (g h : H) :
    Real.sqrt (Real.sqrt (rho (hmul g h))) ≤
      Real.sqrt (Real.sqrt (rho g)) + Real.sqrt (Real.sqrt (rho h)) := by
  let Φ : H → ℂ := fun p => ⟨p.1 ^ 2 + p.2.1 ^ 2, 4 * p.2.2⟩
  let Z : H → ℂ := fun p => ⟨p.1, p.2.1⟩
  have hΦ_norm : ∀ p : H, ‖Φ p‖ = Real.sqrt (rho p) := by
    intro p
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp [Φ, rho]
    ring
  have hZ_norm : ∀ p : H, ‖Z p‖ ≤ Real.sqrt ‖Φ p‖ := by
    intro p
    rw [← Real.sqrt_sq (norm_nonneg (Z p))]
    apply Real.sqrt_le_sqrt
    have hsq : ‖Z p‖ ^ 2 = (Φ p).re := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Z, Φ]
      ring
    rw [hsq]
    exact Complex.re_le_norm (Φ p)
  have hΦ_mul : Φ (hmul g h) = Φ g + Φ h + 2 * (starRingEnd ℂ (Z g)) * Z h := by
    apply Complex.ext
    · simp [Φ, Z, hmul]
      ring
    · simp [Φ, Z, hmul]
      ring
  have hle : ‖Φ (hmul g h)‖ ≤ (Real.sqrt ‖Φ g‖ + Real.sqrt ‖Φ h‖) ^ 2 := by
    calc ‖Φ (hmul g h)‖
        = ‖(Φ g + Φ h) + 2 * (starRingEnd ℂ (Z g)) * Z h‖ := by rw [hΦ_mul]
      _ ≤ ‖Φ g + Φ h‖ + ‖2 * (starRingEnd ℂ (Z g)) * Z h‖ := norm_add_le _ _
      _ ≤ ‖Φ g‖ + ‖Φ h‖ + 2 * ‖Z g‖ * ‖Z h‖ := by
            have h1 : ‖Φ g + Φ h‖ ≤ ‖Φ g‖ + ‖Φ h‖ := norm_add_le _ _
            have h2 : ‖2 * (starRingEnd ℂ (Z g)) * Z h‖ = 2 * ‖Z g‖ * ‖Z h‖ := by
              simp
            linarith
      _ ≤ ‖Φ g‖ + ‖Φ h‖ + 2 * Real.sqrt ‖Φ g‖ * Real.sqrt ‖Φ h‖ := by
            have h1 := hZ_norm g
            have h2 := hZ_norm h
            have h3 : ‖Z g‖ * ‖Z h‖ ≤ Real.sqrt ‖Φ g‖ * Real.sqrt ‖Φ h‖ :=
              mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
            linarith
      _ = (Real.sqrt ‖Φ g‖ + Real.sqrt ‖Φ h‖) ^ 2 := by
            have hg : (Real.sqrt ‖Φ g‖) ^ 2 = ‖Φ g‖ := Real.sq_sqrt (norm_nonneg _)
            have hh : (Real.sqrt ‖Φ h‖) ^ 2 = ‖Φ h‖ := Real.sq_sqrt (norm_nonneg _)
            nlinarith
  rw [← hΦ_norm (hmul g h), ← hΦ_norm g, ← hΦ_norm h]
  have hsqrt := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq (by positivity)] at hsqrt

private lemma modelChecks_proof : ModelChecks := by
  refine
    { assoc := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ => by
        simp only [hmul, Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
      unit := fun ⟨a1, a2, a3⟩ => by
        constructor
        · change (0 + a1, 0 + a2, 0 + a3 + (0 * a2 - 0 * a1) / 2) = (a1, a2, a3)
          simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
        · change (a1 + 0, a2 + 0, a3 + 0 + (a1 * 0 - a2 * 0) / 2) = (a1, a2, a3)
          simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
      inverse := fun ⟨a1, a2, a3⟩ => by
        constructor
        · change (-a1 + a1, -a2 + a2, -a3 + a3 + (-a1 * a2 - -a2 * a1) / 2) = (0, 0, 0)
          simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
        · change (a1 + -a1, a2 + -a2, a3 + -a3 + (a1 * -a2 - a2 * -a1) / 2) = (0, 0, 0)
          simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
      mul_smooth := by
        unfold hmul
        fun_prop
      inv_smooth := by
        unfold hinv
        fun_prop
      commutator_central := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ => by
        simp only [hmul, hinv, Prod.mk.injEq]
        exact ⟨by ring, by ring, by ring⟩
      metric_nonneg := fun _ _ => Real.sqrt_nonneg _
      metric_zero := fun a b => by
        unfold Kdist
        rw [Real.sqrt_eq_zero (Real.sqrt_nonneg _), Real.sqrt_eq_zero (rho_nonneg _),
          rho_eq_zero_iff, hmul_hinv_eq_zero_iff]
      metric_symm := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => by
        unfold Kdist
        congr 2
        simp only [rho, hmul, hinv]
        ring
      metric_triangle := fun a b c => by
        unfold Kdist
        have hcomp : hmul (hinv a) c = hmul (hmul (hinv a) b) (hmul (hinv b) c) := by
          rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases c with ⟨c1, c2, c3⟩
          simp only [hmul, hinv, Prod.mk.injEq]
          exact ⟨by ring, by ring, by ring⟩
        rw [hcomp]
        exact kdist_zero_mul_le _ _
      metric_left := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩ => by
        unfold Kdist
        congr 3
        simp only [hmul, hinv, Prod.mk.injEq]
        exact ⟨by ring, by ring, by ring⟩
      metric_continuous := by
        unfold Kdist rho hmul hinv
        fun_prop
      dil_smooth := by
        unfold dil
        fun_prop
      dil_mul := fun t ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => by
        simp only [dil, hmul, Prod.mk.injEq]
        exact ⟨by ring, by ring, by ring⟩
      dil_one := fun ⟨a1, a2, a3⟩ => by
        simp only [dil, Prod.mk.injEq]
        exact ⟨by ring, by ring, by ring⟩
      dil_comp := fun s t ⟨a1, a2, a3⟩ => by
        simp only [dil, Prod.mk.injEq]
        exact ⟨by ring, by ring, by ring⟩
      homothety := fun t ht ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => by
        unfold Kdist
        have hrho : rho (hmul (hinv (dil t (a1, a2, a3))) (dil t (b1, b2, b3))) =
            t ^ 4 * rho (hmul (hinv (a1, a2, a3)) (b1, b2, b3)) := by
          simp only [rho, hmul, hinv, dil]
          ring
        rw [hrho, Real.sqrt_mul (by positivity),
          show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le] }

private lemma kdist_lt_of_rho_lt {p1 q1 p2 q2 : H}
    (h : rho (hmul (hinv p1) q1) < rho (hmul (hinv p2) q2)) :
    Kdist p1 q1 < Kdist p2 q2 := by
  unfold Kdist
  exact Real.sqrt_lt_sqrt (Real.sqrt_nonneg _)
    (Real.sqrt_lt_sqrt (rho_nonneg _) h)

private lemma solution_aux :
    ModelChecks ∧ ∀ M : ℝ, 0 < M → ∃ (a g : H), M < Kdist 0 a ∧
      Kdist 0 g < Kdist a g ∧ Kdist a (dil (1 / 2) g) < Kdist 0 (dil (1 / 2) g) := by
  refine ⟨modelChecks_proof, fun M hM => ?_⟩
  let s : ℝ := M + 1
  have hs : 0 < s := by positivity
  let a : H := dil s (2, 1, -2)
  let g : H := dil s (0, 2, -4)
  refine ⟨a, g, ?_, ?_, ?_⟩
  · have hrho : rho (hmul (hinv 0) a) = 89 * s ^ 4 := by
      simp only [a, rho, hmul, hinv, dil, Prod.fst_zero, Prod.snd_zero]
      ring
    have hlt : s < Kdist 0 a := by
      unfold Kdist
      rw [hrho, Real.sqrt_mul (by positivity),
        show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
      have h1 : (1 : ℝ) < Real.sqrt (Real.sqrt 89) := by
        rw [show (1 : ℝ) = Real.sqrt (Real.sqrt 1) by norm_num]
        exact Real.sqrt_lt_sqrt (by norm_num) (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      nlinarith
    linarith
  · apply kdist_lt_of_rho_lt
    have h1 : rho (hmul (hinv 0) g) = 272 * s ^ 4 := by
      simp only [g, rho, hmul, hinv, dil, Prod.fst_zero, Prod.snd_zero]
      ring
    have h2 : rho (hmul (hinv a) g) = 281 * s ^ 4 := by
      simp only [a, g, rho, hmul, hinv, dil]
      ring
    rw [h1, h2]
    nlinarith [pow_pos hs 4]
  · apply kdist_lt_of_rho_lt
    have h1 : rho (hmul (hinv a) (dil (1 / 2) g)) = 16 * s ^ 4 := by
      simp only [a, g, rho, hmul, hinv, dil]
      ring
    have h2 : rho (hmul (hinv 0) (dil (1 / 2) g)) = 17 * s ^ 4 := by
      simp only [g, rho, hmul, hinv, dil, Prod.fst_zero, Prod.snd_zero]
      ring
    rw [h1, h2]
    nlinarith [pow_pos hs 4]

end OMA.S_mo_409188

theorem OMA.solution : type_of% @OMA.S_mo_409188.main := OMA.S_mo_409188.solution_aux
