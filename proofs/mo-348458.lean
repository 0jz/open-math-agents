import OMAStatements.S_mo_348458
import Mathlib

namespace OMA.S_mo_348458

open LexTriangle LexSharp

private lemma part1 :
    ∀ (n : ℕ) (S : Set (Fin (n + 1) → ℝ)) (c : Fin (n + 1) → ℝ) (b K t : ℝ),
      0 < b → b ≤ K → 1 ≤ t → (∀ z ∈ S, ∀ i, 0 ≤ z i) →
      (∀ i, b ≤ c i) →
      (∀ (π : Equiv.Perm (Fin (n + 1))) x, OrderedMin S π x →
        ∀ z ∈ S, ∑ i, x i ≤ t * ∑ i, z i) →
      ∀ (σ : Equiv.Perm (Fin (n + 1))), K ≤ c (σ 0) → (∀ i, i ≠ σ 0 → c i ≤ K) →
        ∀ x, OrderedMin S σ x → ∀ z ∈ S,
          b * (∑ i, c i * x i) ≤ (t * K) * ∑ i, c i * z i := by
  intro n S c b K t hb hbK ht hSnonneg hcb htot σ hc0 hcle x hx z hz
  set i0 : Fin (n + 1) := σ 0
  have hxS : x ∈ S := hx.1
  have hx0 : x i0 ≤ z i0 := hx.2 0 z hz (fun j hj => absurd hj (Fin.not_lt_zero j))
  have hsumx : ∑ i, x i ≤ t * ∑ i, z i := htot σ x hx z hz
  have hcx_le : ∑ i, c i * x i ≤ (c i0 - K) * x i0 + K * ∑ i, x i := by
    rw [Finset.mul_sum]
    have hsplit : ∑ i : Fin (n + 1), c i * x i ≤
        ∑ i : Fin (n + 1), ((if i = i0 then (c i0 - K) * x i0 else 0) + K * x i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i = i0
      · subst hi; simp; ring_nf; linarith
      · rw [if_neg hi, zero_add]
        exact mul_le_mul_of_nonneg_right (hcle i hi) (hSnonneg x hxS i)
    calc ∑ i, c i * x i
        ≤ ∑ i, ((if i = i0 then (c i0 - K) * x i0 else 0) + K * x i) := hsplit
      _ = (∑ i, if i = i0 then (c i0 - K) * x i0 else 0) + ∑ i, K * x i :=
          Finset.sum_add_distrib
      _ = (c i0 - K) * x i0 + ∑ i, K * x i := by simp
  have hstep1 : ∑ i, c i * x i ≤ (c i0 - K) * z i0 + K * (t * ∑ i, z i) := by
    have h1 : (c i0 - K) * x i0 ≤ (c i0 - K) * z i0 :=
      mul_le_mul_of_nonneg_left hx0 (by linarith)
    have h2 : K * ∑ i, x i ≤ K * (t * ∑ i, z i) :=
      mul_le_mul_of_nonneg_left hsumx (by linarith)
    linarith
  have hstep2 : b * ∑ i, c i * x i ≤
      b * (c i0 - K) * z i0 + (b * K * t) * ∑ i, z i := by
    have := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hb)
    linarith
  have hstep3 : b * (c i0 - K) * z i0 + (b * K * t) * ∑ i, z i ≤
      (t * K) * ∑ i, c i * z i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    have hlhs : b * (c i0 - K) * z i0 + ∑ i : Fin (n + 1), b * K * t * z i =
        ∑ i : Fin (n + 1), ((if i = i0 then b * (c i0 - K) * z i0 else 0) + b * K * t * z i) := by
      rw [Finset.sum_add_distrib]
      simp
    rw [hlhs]
    refine Finset.sum_le_sum fun i _ => ?_
    have hzi : 0 ≤ z i := hSnonneg z hz i
    by_cases hi : i = i0
    · subst hi
      rw [if_pos rfl]
      have hcoeff : b * (c i0 - K) + b * K * t ≤ t * K * c i0 := by
        have h1 : b * c i0 ≤ K * c i0 :=
          mul_le_mul_of_nonneg_right hbK (by linarith [hcb i0])
        have h2 : (t - 1) * K * b ≤ (t - 1) * K * c i0 := by
          have hK0 : 0 ≤ (t - 1) * K := mul_nonneg (by linarith) (by linarith)
          exact mul_le_mul_of_nonneg_left (hcb i0) hK0
        linarith
      nlinarith
    · rw [if_neg hi, zero_add]
      have hcoeff : b * K * t ≤ t * K * c i := by
        have htK0 : 0 ≤ t * K := mul_nonneg (by linarith) (by linarith)
        have := mul_le_mul_of_nonneg_left (hcb i) htK0
        linarith
      nlinarith
  exact le_trans hstep2 hstep3

private lemma mem_P_decomp {t u : ℝ} {x : Point} (hx : x ∈ P t u) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      x = α • A t + β • B t + γ • D u := by
  let T : Set Point :=
    {y | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      y = α • A t + β • B t + γ • D u}
  have hTconv : Convex ℝ T := by
    intro y1 hy1 y2 hy2 p q hp hq hpq
    rcases hy1 with ⟨α1, β1, γ1, hα1, hβ1, hγ1, hs1, rfl⟩
    rcases hy2 with ⟨α2, β2, γ2, hα2, hβ2, hγ2, hs2, rfl⟩
    refine ⟨p * α1 + q * α2, p * β1 + q * β2, p * γ1 + q * γ2,
      by nlinarith, by nlinarith, by nlinarith, by linear_combination p * hs1 + q * hs2 + hpq, ?_⟩
    ext i
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsub : ({A t, B t, D u} : Set Point) ⊆ T := by
    rintro y (rfl | rfl | rfl)
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  exact convexHull_min hsub hTconv hx

private lemma A_mem_P (t u : ℝ) : A t ∈ P t u :=
  subset_convexHull ℝ _ (by simp)

private lemma B_mem_P (t u : ℝ) : B t ∈ P t u :=
  subset_convexHull ℝ _ (by simp)

private lemma D_mem_P (t u : ℝ) : D u ∈ P t u :=
  subset_convexHull ℝ _ (by simp)

private lemma coord_decomp {t u α β γ : ℝ} {x : Point}
    (hx : x = α • A t + β • B t + γ • D u) :
    x 0 = α * t + γ * u ∧ x 1 = β * t + γ * u ∧ x 2 = γ * (1 - 2 * u) := by
  subst hx
  refine ⟨?_, ?_, ?_⟩ <;> simp [A, B, D]

private lemma lexMin_B_of_sigma0_eq_0 {t u : ℝ} (ht : 1 ≤ t) (hu0 : 0 < u)
    (σ : Equiv.Perm (Fin 3)) (h0 : σ 0 = 0) :
    ∀ x, LexMin (P t u) σ x ↔ x = B t := by
  intro x
  constructor
  · intro hx
    rcases mem_P_decomp hx.1 with ⟨α, β, γ, hα, hβ, hγ, hsum, hxeq⟩
    have hx0le : x 0 ≤ B t 0 := by
      rw [← h0]
      exact hx.2 0 (B t) (B_mem_P t u) (fun j hj => absurd hj (Fin.not_lt_zero j))
    have hc := coord_decomp hxeq
    have hB0 : B t 0 = 0 := by simp [B]
    have hα0 : α = 0 := by nlinarith
    have hγ0 : γ = 0 := by nlinarith
    have hβ1 : β = 1 := by linarith
    rw [hxeq, hα0, hβ1, hγ0]
    simp
  · rintro rfl
    refine ⟨B_mem_P t u, fun i z hz hprev => ?_⟩
    rcases mem_P_decomp hz with ⟨α, β, γ, hα, hβ, hγ, hsum, hzeq⟩
    have hc := coord_decomp hzeq
    by_cases hi0 : i = 0
    · subst hi0
      rw [h0]
      have hB0 : B t 0 = 0 := by simp [B]
      rw [hB0, hc.1]
      nlinarith
    · have h0lt : (0 : Fin 3) < i := Fin.pos_of_ne_zero hi0
      have hz0 : z 0 = B t 0 := by
        have := hprev 0 h0lt
        rwa [h0] at this
      have hB0 : B t 0 = 0 := by simp [B]
      have hα0 : α = 0 := by nlinarith
      have hγ0 : γ = 0 := by nlinarith
      have hβ1 : β = 1 := by linarith
      have hzB : z = B t := by rw [hzeq, hα0, hβ1, hγ0]; simp
      rw [hzB]

private lemma lexMin_A_of_sigma0_eq_1 {t u : ℝ} (ht : 1 ≤ t) (hu0 : 0 < u)
    (σ : Equiv.Perm (Fin 3)) (h0 : σ 0 = 1) :
    ∀ x, LexMin (P t u) σ x ↔ x = A t := by
  intro x
  constructor
  · intro hx
    rcases mem_P_decomp hx.1 with ⟨α, β, γ, hα, hβ, hγ, hsum, hxeq⟩
    have hx1le : x 1 ≤ A t 1 := by
      rw [← h0]
      exact hx.2 0 (A t) (A_mem_P t u) (fun j hj => absurd hj (Fin.not_lt_zero j))
    have hc := coord_decomp hxeq
    have hA1 : A t 1 = 0 := by simp [A]
    have hβ0 : β = 0 := by nlinarith
    have hγ0 : γ = 0 := by nlinarith
    have hα1 : α = 1 := by linarith
    rw [hxeq, hα1, hβ0, hγ0]
    simp
  · rintro rfl
    refine ⟨A_mem_P t u, fun i z hz hprev => ?_⟩
    rcases mem_P_decomp hz with ⟨α, β, γ, hα, hβ, hγ, hsum, hzeq⟩
    have hc := coord_decomp hzeq
    by_cases hi0 : i = 0
    · subst hi0
      rw [h0]
      have hA1 : A t 1 = 0 := by simp [A]
      rw [hA1, hc.2.1]
      nlinarith
    · have h0lt : (0 : Fin 3) < i := Fin.pos_of_ne_zero hi0
      have hz1 : z 1 = A t 1 := by
        have := hprev 0 h0lt
        rwa [h0] at this
      have hA1 : A t 1 = 0 := by simp [A]
      have hβ0 : β = 0 := by nlinarith
      have hγ0 : γ = 0 := by nlinarith
      have hα1 : α = 1 := by linarith
      have hzA : z = A t := by rw [hzeq, hα1, hβ0, hγ0]; simp
      rw [hzA]

private lemma lexMin_B_of_sigma0_2_sigma1_0 {t u : ℝ} (ht : 1 ≤ t) (hu1 : u < 1 / 2)
    (σ : Equiv.Perm (Fin 3)) (h0 : σ 0 = 2) (h1 : σ 1 = 0) :
    ∀ x, LexMin (P t u) σ x ↔ x = B t := by
  intro x
  constructor
  · intro hx
    rcases mem_P_decomp hx.1 with ⟨α, β, γ, hα, hβ, hγ, hsum, hxeq⟩
    have hx2le : x 2 ≤ B t 2 := by
      rw [← h0]
      exact hx.2 0 (B t) (B_mem_P t u) (fun j hj => absurd hj (Fin.not_lt_zero j))
    have hc := coord_decomp hxeq
    have hB2 : B t 2 = 0 := by simp [B]
    have hγ0 : γ = 0 := by nlinarith
    have hx2 : x 2 = 0 := by rw [hc.2.2, hγ0]; ring
    have hx0le : x 0 ≤ B t 0 := by
      rw [← h1]
      refine hx.2 1 (B t) (B_mem_P t u) fun j hj => ?_
      have hj0 : j = 0 := by fin_cases j <;> simp_all
      subst hj0
      rw [h0, hB2, hx2]
    have hB0 : B t 0 = 0 := by simp [B]
    have hα0 : α = 0 := by nlinarith
    have hβ1 : β = 1 := by linarith
    rw [hxeq, hα0, hβ1, hγ0]
    simp
  · rintro rfl
    refine ⟨B_mem_P t u, fun i z hz hprev => ?_⟩
    rcases mem_P_decomp hz with ⟨α, β, γ, hα, hβ, hγ, hsum, hzeq⟩
    have hc := coord_decomp hzeq
    have hB0 : B t 0 = 0 := by simp [B]
    have hB2 : B t 2 = 0 := by simp [B]
    fin_cases i
    · change B t (σ 0) ≤ z (σ 0)
      rw [h0, hB2, hc.2.2]
      nlinarith
    · change B t (σ 1) ≤ z (σ 1)
      have hz2 : z 2 = B t 2 := by
        have := hprev 0 (by decide)
        rwa [h0] at this
      have hγ0 : γ = 0 := by nlinarith
      rw [h1, hB0, hc.1, hγ0]
      nlinarith
    · have hz2 : z 2 = B t 2 := by
        have := hprev 0 (by decide)
        rwa [h0] at this
      have hz0 : z 0 = B t 0 := by
        have := hprev 1 (by decide)
        rwa [h1] at this
      have hγ0 : γ = 0 := by nlinarith
      have hα0 : α = 0 := by nlinarith
      have hβ1 : β = 1 := by linarith
      have hzB : z = B t := by rw [hzeq, hα0, hβ1, hγ0]; simp
      rw [hzB]

private lemma lexMin_A_of_sigma0_2_sigma1_1 {t u : ℝ} (ht : 1 ≤ t) (hu1 : u < 1 / 2)
    (σ : Equiv.Perm (Fin 3)) (h0 : σ 0 = 2) (h1 : σ 1 = 1) :
    ∀ x, LexMin (P t u) σ x ↔ x = A t := by
  intro x
  constructor
  · intro hx
    rcases mem_P_decomp hx.1 with ⟨α, β, γ, hα, hβ, hγ, hsum, hxeq⟩
    have hx2le : x 2 ≤ A t 2 := by
      rw [← h0]
      exact hx.2 0 (A t) (A_mem_P t u) (fun j hj => absurd hj (Fin.not_lt_zero j))
    have hc := coord_decomp hxeq
    have hA2 : A t 2 = 0 := by simp [A]
    have hγ0 : γ = 0 := by nlinarith
    have hx2 : x 2 = 0 := by rw [hc.2.2, hγ0]; ring
    have hx1le : x 1 ≤ A t 1 := by
      rw [← h1]
      refine hx.2 1 (A t) (A_mem_P t u) fun j hj => ?_
      have hj0 : j = 0 := by fin_cases j <;> simp_all
      subst hj0
      rw [h0, hA2, hx2]
    have hA1 : A t 1 = 0 := by simp [A]
    have hβ0 : β = 0 := by nlinarith
    have hα1 : α = 1 := by linarith
    rw [hxeq, hα1, hβ0, hγ0]
    simp
  · rintro rfl
    refine ⟨A_mem_P t u, fun i z hz hprev => ?_⟩
    rcases mem_P_decomp hz with ⟨α, β, γ, hα, hβ, hγ, hsum, hzeq⟩
    have hc := coord_decomp hzeq
    have hA1 : A t 1 = 0 := by simp [A]
    have hA2 : A t 2 = 0 := by simp [A]
    fin_cases i
    · change A t (σ 0) ≤ z (σ 0)
      rw [h0, hA2, hc.2.2]
      nlinarith
    · change A t (σ 1) ≤ z (σ 1)
      have hz2 : z 2 = A t 2 := by
        have := hprev 0 (by decide)
        rwa [h0] at this
      have hγ0 : γ = 0 := by nlinarith
      rw [h1, hA1, hc.2.1, hγ0]
      nlinarith
    · have hz2 : z 2 = A t 2 := by
        have := hprev 0 (by decide)
        rwa [h0] at this
      have hz1 : z 1 = A t 1 := by
        have := hprev 1 (by decide)
        rwa [h1] at this
      have hγ0 : γ = 0 := by nlinarith
      have hβ0 : β = 0 := by nlinarith
      have hα1 : α = 1 := by linarith
      have hzA : z = A t := by rw [hzeq, hα1, hβ0, hγ0]; simp
      rw [hzA]

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma part2 :
    ∀ b K M t C : ℝ, 0 < b → b ≤ K → K ≤ M → 1 ≤ t → 0 ≤ C → C * b < t * K →
      ∃ u : ℝ, 0 < u ∧ u < 1 / 2 ∧
        (∀ x ∈ P t u, ∀ i, 0 ≤ x i) ∧
        D u ∈ P t u ∧ (∑ i, D u i) = 1 ∧ (∀ z ∈ P t u, 1 ≤ ∑ i, z i) ∧
        0 < cost (weights b K M) (D u) ∧
        (∀ σ, ∃! x, LexMin (P t u) σ x) ∧
        (∀ σ x, LexMin (P t u) σ x →
          (∑ i, x i) = t ∧ C * cost (weights b K M) (D u) < cost (weights b K M) x) := by
  intro b K M t C hb hbK hKM ht hC hCb
  have hden : 0 < 2 * (C * (M + K) + 1) := by nlinarith
  let u : ℝ := min (1 / 4) ((t * K - C * b) / (2 * (C * (M + K) + 1)))
  have hu0 : 0 < u := lt_min (by norm_num) (div_pos (by linarith) hden)
  have hu1 : u < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hu_le : u ≤ (t * K - C * b) / (2 * (C * (M + K) + 1)) := min_le_right _ _
  refine ⟨u, hu0, hu1, ?_, D_mem_P t u, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx i
    rcases mem_P_decomp hx with ⟨α, β, γ, hα, hβ, hγ, hsum, hxeq⟩
    have hc := coord_decomp hxeq
    fin_cases i
    · change 0 ≤ x 0; rw [hc.1]; nlinarith
    · change 0 ≤ x 1; rw [hc.2.1]; nlinarith
    · change 0 ≤ x 2; rw [hc.2.2]; nlinarith
  · simp [Fin.sum_univ_three, D]; ring
  · intro z hz
    rcases mem_P_decomp hz with ⟨α, β, γ, hα, hβ, hγ, hsum, hzeq⟩
    have hc := coord_decomp hzeq
    rw [Fin.sum_univ_three, hc.1, hc.2.1, hc.2.2]
    nlinarith
  · simp [cost, weights, D, Fin.sum_univ_three]
    nlinarith
  · intro σ
    rcases fin3_cases (σ 0) with h0 | h0 | h0
    · exact ⟨B t, (lexMin_B_of_sigma0_eq_0 ht hu0 σ h0 (B t)).mpr rfl,
        fun y hy => (lexMin_B_of_sigma0_eq_0 ht hu0 σ h0 y).mp hy⟩
    · exact ⟨A t, (lexMin_A_of_sigma0_eq_1 ht hu0 σ h0 (A t)).mpr rfl,
        fun y hy => (lexMin_A_of_sigma0_eq_1 ht hu0 σ h0 y).mp hy⟩
    · have hne : σ 1 ≠ 2 := by
        intro h1
        have := σ.injective (h1.trans h0.symm)
        exact absurd this (by decide)
      rcases fin3_cases (σ 1) with h1 | h1 | h1
      · exact ⟨B t, (lexMin_B_of_sigma0_2_sigma1_0 ht hu1 σ h0 h1 (B t)).mpr rfl,
          fun y hy => (lexMin_B_of_sigma0_2_sigma1_0 ht hu1 σ h0 h1 y).mp hy⟩
      · exact ⟨A t, (lexMin_A_of_sigma0_2_sigma1_1 ht hu1 σ h0 h1 (A t)).mpr rfl,
          fun y hy => (lexMin_A_of_sigma0_2_sigma1_1 ht hu1 σ h0 h1 y).mp hy⟩
      · exact absurd h1 hne
  · intro σ x hx
    have hAB : x = A t ∨ x = B t := by
      rcases fin3_cases (σ 0) with h0 | h0 | h0
      · exact Or.inr ((lexMin_B_of_sigma0_eq_0 ht hu0 σ h0 x).mp hx)
      · exact Or.inl ((lexMin_A_of_sigma0_eq_1 ht hu0 σ h0 x).mp hx)
      · have hne : σ 1 ≠ 2 := by
          intro h1
          exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
        rcases fin3_cases (σ 1) with h1 | h1 | h1
        · exact Or.inr ((lexMin_B_of_sigma0_2_sigma1_0 ht hu1 σ h0 h1 x).mp hx)
        · exact Or.inl ((lexMin_A_of_sigma0_2_sigma1_1 ht hu1 σ h0 h1 x).mp hx)
        · exact absurd h1 hne
    have hcostD : cost (weights b K M) (D u) ≤ b + (M + K) * u := by
      simp [cost, weights, D, Fin.sum_univ_three]
      nlinarith
    have hCcostD : C * cost (weights b K M) (D u) < t * K := by
      have h1 : C * cost (weights b K M) (D u) ≤ C * b + C * (M + K) * u := by nlinarith
      have h2 : u * (2 * (C * (M + K) + 1)) ≤ t * K - C * b :=
        (le_div_iff₀ hden).mp hu_le
      nlinarith
    rcases hAB with rfl | rfl
    · refine ⟨by simp [Fin.sum_univ_three, A], ?_⟩
      have hcostA : cost (weights b K M) (A t) = M * t := by
        simp [cost, weights, A, Fin.sum_univ_three]
      rw [hcostA]
      nlinarith
    · refine ⟨by simp [Fin.sum_univ_three, B], ?_⟩
      have hcostB : cost (weights b K M) (B t) = K * t := by
        simp [cost, weights, B, Fin.sum_univ_three]
      rw [hcostB]
      linarith

end OMA.S_mo_348458

theorem OMA.solution : type_of% @OMA.S_mo_348458.main :=
  ⟨OMA.S_mo_348458.part1, OMA.S_mo_348458.part2⟩
